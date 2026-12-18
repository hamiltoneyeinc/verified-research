// Full-graph R(6,8) search. Only the optional hot Hamiltonian and diagnostics
// distinguish the first 101 labels. Every edge has positive proposal probability.
#include <algorithm>
#include <array>
#include <atomic>
#include <barrier>
#include <bit>
#include <charconv>
#include <chrono>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <mutex>
#include <numeric>
#include <random>
#include <stdexcept>
#include <thread>
#include <vector>

using namespace std;
namespace fs = filesystem;
using Clock = chrono::steady_clock;
using RNG = mt19937_64;
constexpr int N = 192, P = 101, LIMIT = 1000000;
constexpr int edges(int n) { return n * (n - 1) / 2; }
constexpr int edge(int u, int v) { return edges(max(u, v)) + min(u, v); }
constexpr int M = edges(N);
struct Ends { int u, v; };
static const auto ends_of = [] {
    array<Ends, M> a{};
    for (int v = 1; v < N; ++v)
        for (int u = 0; u < v; ++u) a[edge(u, v)] = {u, v};
    return a;
}();
static void check(bool ok, const string& msg) { if (!ok) throw runtime_error(msg); }
static int pick(RNG& rng, int n) { return uniform_int_distribution<int>(0, n-1)(rng); }
static double log_draw(RNG& rng) { return log(1.0 - generate_canonical<double, 53>(rng)); }

struct BS {
    uint64_t a = 0, b = 0, c = 0;
    uint64_t& word(int i) { return i < 64 ? a : i < 128 ? b : c; }
    void set(int i) { word(i) |= 1ULL << (i & 63); }
    void reset(int i) { word(i) &= ~(1ULL << (i & 63)); }
    bool test(int i) const { return ((i < 64 ? a : i < 128 ? b : c) >> (i & 63)) & 1; }
    bool any() const { return a | b | c; }
    int count() const { return popcount(a) + popcount(b) + popcount(c); }
    BS operator&(BS x) const { return {a & x.a, b & x.b, c & x.c}; }
    BS without(BS x) const { return {a & ~x.a, b & ~x.b, c & ~x.c}; }
    int pop() {
        int i = a ? countr_zero(a) : b ? 64+countr_zero(b) : 128+countr_zero(c);
        reset(i);
        return i;
    }
};

template<int K>
static uint64_t count_k(const BS* adj, BS cand, uint64_t cap = UINT64_MAX) {
    uint64_t sum = 0;
    while (cand.count() >= K) {
        int u = cand.pop();
        if constexpr (K == 2) sum += (cand & adj[u]).count();
        else sum += count_k<K-1>(adj, cand & adj[u], cap - sum);
        if (sum >= cap) return cap;
    }
    return sum;
}

struct Clique {
    int k;
    uint8_t v[8]{};
    template<class F> void each(F f) const {
        int slot = 0;
        for (int i = 1; i < k; ++i)
            for (int j = 0; j < i; ++j) f(edge(v[i], v[j]), slot++);
    }
    int random_edge(RNG& rng) const {
        auto [i, j] = ends_of[pick(rng, edges(k))];
        return edge(v[i], v[j]);
    }
};
template<class F>
static bool enumerate(const BS* adj, BS cand, Clique& c, int d, F& visit) {
    if (d == c.k) return visit(c);
    while (cand.count() >= c.k - d) {
        int u = cand.pop();
        c.v[d] = u;
        if (!enumerate(adj, cand & adj[u], c, d+1, visit)) return false;
    }
    return true;
}

using Key = array<uint64_t, (M+63)/64>;
static int hamming(const Key& x, const Key& y, int m, int cap = M) {
    int d = 0;
    for (int i = (m+63)/64; i-- > 0 && d < cap;) d += popcount(x[i] ^ y[i]);
    return d;
}

struct Graph {
    int n = 0, reds = 0;
    BS adj[2][N]{};
    Key key{};
    bool red(int e) const { return (key[e/64] >> (e%64)) & 1; }
    void paint(int e, bool r) {
        auto [u,v] = ends_of[e];
        if (r != red(e)) {
            key[e/64] ^= 1ULL << (e%64);
            reds += r ? 1 : -1;
        }
        adj[r][u].set(v); adj[r][v].set(u);
        adj[!r][u].reset(v); adj[!r][v].reset(u);
    }
    BS vertices() const {
        BS all;
        for (int i = 0; i < n; ++i) all.set(i);
        return all;
    }
    pair<uint64_t,uint64_t> verify() const {
        BS all = vertices(), blue[N];
        for (int i = 0; i < n; ++i) {
            blue[i] = all.without(adj[1][i]);
            blue[i].reset(i);
        }
        return {count_k<6>(adj[1], all), count_k<8>(blue, all)};
    }
    static Graph load(const fs::path& path) {
        ifstream in(path);
        vector<string> rows;
        for (string line; in >> line;) rows.push_back(line);
        Graph g;
        g.n = int(rows.size());
        check(in.eof() && g.n >= 1 && g.n <= N, "Cannot read 1..192 rows from " + path.string());
        for (int v = 0; v < g.n; ++v) {
            check(int(rows[v].size()) == g.n && rows[v][v] == '0', "Invalid matrix row in " + path.string());
            for (int u = 0; u < v; ++u) {
                char c = rows[v][u];
                check((c == '0' || c == '1') && c == rows[u][v], "Invalid edge in " + path.string());
                g.paint(edge(u,v), c == '1');
            }
        }
        return g;
    }
    void save(const fs::path& path) const {
        fs::path tmp = path.string() + ".tmp";
        ofstream out;
        out.exceptions(ios::failbit | ios::badbit);
        out.open(tmp);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) out << int(adj[1][i].test(j));
            out << '\n';
        }
        out.close();
        fs::rename(tmp, path);
    }
    uint64_t through(int e, bool r, uint64_t cap) const {
        auto [u,v] = ends_of[e];
        auto a = adj[r];
        BS b = a[u] & a[v];
        return r ? count_k<4>(a, b, cap) : count_k<6>(a, b, cap);
    }
    void extend(int target, double p, RNG& rng);
};

// An incidence entry packs a dense clique ID and the edge's slot in it.
// Back pointers allow both vectors to swap-pop in O(k^2) per removed clique.
struct Conflict : Clique {
    int back[28]{};
    int weight = 1;
    bool soft = false;
};
struct State : Graph {
    const Graph* seed;
    vector<Conflict> bad;
    vector<vector<int>> member;
    vector<int> soft_hits, cached;
    BS valid[N]{}, changed[P]{}, touched{};
    int nr = 0, soft = 0, h = 0, core = 0;
    int energy() const { return int(bad.size()); }
    int hits(int e) const { return int(member[e].size()); }
    void track(int e, bool diff) {
        h += diff ? 1 : -1;
        if (e >= edges(P)) return;
        core += diff ? 1 : -1;
        auto [u,v] = ends_of[e];
        if (diff) {
            changed[u].set(v); changed[v].set(u);
            touched.set(u); touched.set(v);
        } else {
            changed[u].reset(v); changed[v].reset(u);
            if (!changed[u].any()) touched.reset(u);
            if (!changed[v].any()) touched.reset(v);
        }
    }
    State(const Graph& g, const Graph& ref) : Graph(g), seed(&ref),
        member(edges(n)), soft_hits(edges(n)), cached(edges(n)) {
        check(n == ref.n, "Replica sizes differ");
        for (int e = 0; e < edges(n); ++e) if (red(e) != ref.red(e)) track(e, true);
        auto insert = [&](const Clique& c) { add(c); return true; };
        for (int r : {1,0}) {
            Clique c{r ? 6 : 8};
            enumerate(adj[r], vertices(), c, 0, insert);
        }
    }
    bool discounted(const Clique& c, int skip = -1) const {
        if (!core) return false;
        BS seen;
        for (int i = 0; i < c.k; ++i) {
            int v = c.v[i];
            if (v >= P) continue;
            if ((changed[v] & seen).any() && !(i == 1 && edge(v,c.v[0]) == skip)) return true;
            seen.set(v);
        }
        return false;
    }
    void add(const Clique& c) {
        int id = energy();
        if (id >= LIMIT) throw runtime_error("More than 1M conflicts in search state");
        Conflict& b = bad.emplace_back(Conflict{c});
        b.soft = discounted(c);
        nr += c.k == 6;
        soft += b.soft;
        c.each([&](int e, int j) {
            b.back[j] = hits(e);
            member[e].push_back(id*32+j);
            soft_hits[e] += b.soft;
        });
    }
    void remove(int id) {
        const Conflict& b = bad[id];
        nr -= b.k == 6;
        soft -= b.soft;
        b.each([&](int e, int j) {
            auto& m = member[e];
            int last = m.back();
            bad[last/32].back[last%32] = b.back[j];
            m[b.back[j]] = last;
            m.pop_back();
            soft_hits[e] -= b.soft;
        });
        if (id != energy()-1) {
            bad[id] = bad.back();
            bad[id].each([&](int e, int j) { member[e][bad[id].back[j]] = id*32+j; });
        }
        bad.pop_back();
    }
    int created(int e, int cap) {
        if (cap <= 0) return 0;
        auto [u,v] = ends_of[e];
        if (valid[u].test(v)) {
            int z = cached[e];
            if (z >= 0) return min(z, cap);
            if (-z >= cap) return cap;
        }
        int z = int(through(e, !red(e), cap));
        valid[u].set(v);
        cached[e] = z == cap ? -z : z;
        return z;
    }
    void flip(int e) {
        auto [u,v] = ends_of[e];
        bool r = !red(e);
        bool empty = valid[u].test(v) && cached[e] == 0;
        int removed = hits(e);
        // A disjoint candidate must lie in a common neighborhood. Incident
        // candidates can have mixed colors to u,v, so clear both stars too.
        valid[u] = valid[v] = {};
        for (int i = 0; i < v; ++i) {
            valid[i].reset(u);
            valid[i].reset(v);
        }
        for (const auto& a : adj) {
            BS group = a[u] & a[v];
            for (BS rows = group; rows.any();) {
                int x = rows.pop();
                valid[x] = valid[x].without(group);
            }
        }
        while (hits(e)) remove(member[e].back()/32);
        paint(e, r);
        track(e, r != seed->red(e));
        // The inverse move creates exactly the cliques just removed.
        cached[e] = removed;
        valid[u].set(v);
        if (empty) return;
        Clique c{r ? 6 : 8};
        c.v[0] = u; c.v[1] = v;
        auto insert = [&](const Clique& cl) { add(cl); return true; };
        enumerate(adj[r], adj[r][u] & adj[r][v], c, 2, insert);
    }
};

void Graph::extend(int target, double p, RNG& rng) {
    check(target >= n && target <= N, "Invalid extension size");
    while (n < target) {
        int v = n++, best = LIMIT+1;
        vector<int> row(v);
        iota(row.begin(), row.end(), edges(v));
        for (int trial = 0; trial < 8 && best; ++trial) {
            Graph g = *this;
            shuffle(row.begin(), row.end(), rng);
            int model = pick(rng,v);
            for (int e : row) {
                int u = ends_of[e].u;
                bool r = trial < 4 ? bernoulli_distribution(p)(rng) : (model == u || g.adj[1][model].test(u));
                g.paint(e,r);
            }
            for (int e : row) {
                bool r = g.red(e);
                auto old = g.through(e,r,UINT64_MAX);
                if (old && g.through(e,!r,old) < old) g.paint(e,!r);
            }
            State s(g,g);
            int until[N]{};
            for (int step = 0; step <= 160; ++step) {
                if (s.energy() < best) { best = s.energy(); *this = s; }
                if (!best || step == 160) break;
                int move = -1, delta = LIMIT, ties = 0;
                for (int e : row) {
                    if (until[e-edges(v)] > step) continue;
                    int cap = s.hits(e) + delta + 1;
                    if (cap <= 0) continue;
                    int z = s.created(e,cap);
                    if (z == cap) continue;
                    int d = z-s.hits(e);
                    if (d < delta) { delta = d; ties = 0; }
                    if (!pick(rng,++ties)) move = e;
                }
                if (move < 0) break;
                s.flip(move);
                until[move-edges(v)] = step + 5 + pick(rng,6);
            }
        }
    }
}

static const string seed135 = "overnight_seg08_v3/best_135_E1.txt";
static const string seed134 = "/root/.trio/projects/research-fleet-launch-20261217/repos/"
                              "verified-research/experiments/ramsey-n134-ext-unsat/controls/n134-gpt-6.1-sol.txt";
struct Config {
    string input = seed135, mode = "hybrid";
    fs::path dir, out = "pt_selftest/run";
    int target = 0, threads = 4, replicas = 8, seconds = 30, report = 30, batch = 1024;
    int threshold = 3, distance = 40, lock = 600, stuck = 100;
    int surgery_thresh = 10, quench_thresh = 8, r6_weight = 1;
    double init_red = .435, tmin = .16, tmax = .428, core_max = 9.6;
    uint64_t seed = 68;
    bool test = false;
    bool pt() const { return mode == "pt" || mode == "hybrid"; }
};
static Config parse(int argc, char** argv) {
    Config c;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--self-test") { c.test = true; continue; }
        if (a == "--help") {
            cout << "r68_diffusive_pt [--self-test] [--input FILE] [--seed-dir DIR] [--outdir DIR]\n"
                 << "  --mode pt|hybrid|tabu|surgery --threads T --replicas R --seconds S (0 unlimited)\n"
                 << "  --extend-to N --init-red P --seed S --report-sec S --save-thresh E --min-hamming H\n"
                 << "  --tmin T --tmax T --core-tmax T (0 for plain E) --batch N --lock-steps L --stuck N\n"
                 << "  --surgery-thresh E --quench-thresh E --r6-weight W\n";
            exit(0);
        }
        check(++i < argc, "Missing value for " + a);
        string v = argv[i];
        auto number = [&](auto& dest) {
            auto [p, ec] = from_chars(v.data(), v.data()+v.size(), dest);
            check(ec == errc{} && p == v.data()+v.size(), "Invalid value for " + a);
        };
        if (a == "--input") c.input = v;
        else if (a == "--mode") c.mode = v;
        else if (a == "--outdir") c.out = v;
        else if (a == "--seed-dir") c.dir = v;
        else if (a == "--extend-to") number(c.target);
        else if (a == "--init-red") number(c.init_red);
        else if (a == "--seed") number(c.seed);
        else if (a == "--seconds") number(c.seconds);
        else if (a == "--report-sec") number(c.report);
        else if (a == "--save-thresh") number(c.threshold);
        else if (a == "--min-hamming") number(c.distance);
        else if (a == "--threads") number(c.threads);
        else if (a == "--replicas") number(c.replicas);
        else if (a == "--batch") number(c.batch);
        else if (a == "--tmin") number(c.tmin);
        else if (a == "--tmax") number(c.tmax);
        else if (a == "--core-tmax") number(c.core_max);
        else if (a == "--lock-steps") number(c.lock);
        else if (a == "--stuck") number(c.stuck);
        else if (a == "--surgery-thresh") number(c.surgery_thresh);
        else if (a == "--quench-thresh") number(c.quench_thresh);
        else if (a == "--r6-weight") number(c.r6_weight);
        else throw runtime_error("Unknown option " + a);
    }
    check(c.pt() || c.mode == "surgery" || c.mode == "tabu", "Invalid mode");
    check(c.threads > 0 && c.replicas > 0 && c.replicas <= 512 && c.seconds >= 0 && c.report > 0 &&
          c.batch > 0 && c.distance >= 1 && c.threshold >= 0 && c.target >= 0 && c.target <= N &&
          c.lock > 0 && c.stuck > 0 && c.surgery_thresh >= 0 && c.quench_thresh >= 0 &&
          c.r6_weight >= 1 && c.r6_weight <= 32 && c.init_red >= 0 && c.init_red <= 1 &&
          c.tmin >= .0001 && c.tmax >= c.tmin && c.tmax <= 10000 &&
          c.core_max >= 0 && c.core_max <= 10000, "Invalid search parameters");
    return c;
}

struct Temperature {
    double t, defect;
    double cost(int total, int soft) const { return (total-soft)/t + soft/defect; }
    double cost(const State& s) const { return cost(s.energy(), s.soft); }
};
static Temperature ladder(const Config& c, int i) {
    double x = double(i) / max(1,c.replicas-1);
    // Compress the log spacing towards the high-variance hot end.
    double t = c.tmin * pow(c.tmax/c.tmin, pow(x,.75));
    double td = c.core_max && i ? c.tmin * pow(c.core_max/c.tmin, pow(x,.75)) : t;
    return {t, max(t,td)};
}
static bool exchange(unique_ptr<State>& a, unique_ptr<State>& b, Temperature l, Temperature r, RNG& rng) {
    if (log_draw(rng) > l.cost(*a)+r.cost(*b)-l.cost(*b)-r.cost(*a)) return false;
    swap(a,b);
    return true;
}

// The proposal is a mixture, so even moves that erase the last conflict have
// reverse support. The cheap-edge list stays fixed across all replicas.
struct Kernel {
    vector<int> cheap;
    vector<double> base;
    explicit Kernel(State& s) {
        int m = edges(s.n);
        for (int e = 0; e < m; ++e) if (s.created(e, 9) < 9) cheap.push_back(e);
        base.assign(m, (cheap.empty() ? .9 : .5)/m);
        for (int e : cheap) base[e] += .4/cheap.size();
    }
    static double creation_cost(State& s, int e, Temperature t, double budget, int& z) {
        bool new_defect = e < edges(P) && s.red(e) == s.seed->red(e);
        auto [u,v] = ends_of[e];
        bool r = !s.red(e);
        auto a = s.adj[r];
        BS common = a[u] & a[v];
        bool mixed = false;
        if (!new_defect && t.t != t.defect && s.core) {
            BS possible = common;
            possible.set(u); possible.set(v);
            possible = possible & s.touched;
            while (possible.any() && !mixed) {
                int x = possible.pop();
                mixed = (s.changed[x] & possible).any();
            }
        }
        if (!mixed) {
            double temp = new_defect ? t.defect : t.t;
            int cap = int(min(double(LIMIT+1), budget*temp + 1));
            z = s.created(e, cap);
            if (z == cap && z/temp <= budget) {
                z = s.created(e,LIMIT+1);
                check(z <= LIMIT, "Proposal exceeds state capacity");
            }
            return z/temp;
        }
        // Mixed-cost cliques. Skip the proposed edge itself if reverting
        // a core change. Every other changed edge survives the proposal.
        Clique c{r ? 6 : 8};
        c.v[0] = u; c.v[1] = v;
        int soft = 0;
        z = 0;
        auto visit = [&](const Clique& cl) {
            ++z;
            soft += s.discounted(cl, e);
            return t.cost(z,soft) <= budget;
        };
        enumerate(a, common, c, 2, visit);
        return t.cost(z,soft);
    }
    bool step(State& s, Temperature t, RNG& rng) const {
        int choice = pick(rng, 10);
        int e = choice == 0 ? s.bad[pick(rng,s.energy())].random_edge(rng)
              : choice <= 4 && !cheap.empty() ? cheap[pick(rng,cheap.size())] : pick(rng,base.size());
        int h = s.hits(e), k = s.red(e) ? edges(6) : edges(8);
        int reverse_k = edges(6)+edges(8)-k;
        double q = base[e] + .1*h/(k*s.energy());
        double max_reverse = base[e] + .1/reverse_k;
        double credit = t.cost(h, s.soft_hits[e]) - log_draw(rng);
        // Even if all remaining conflicts contain e, q(reverse) cannot
        // exceed max_reverse. A capped count can therefore only reject.
        double budget = credit + log(max_reverse/q);
        if (budget < 0) {
            if (h != s.energy() || s.created(e,1)) return false;
            s.flip(e);
            return true;
        }
        int z;
        double cost = creation_cost(s,e,t,budget,z);
        if (cost > budget) return false;
        int after = s.energy()-h+z;
        double reverse = base[e] + (after ? .1*z/(reverse_k*after) : 0);
        if (after && cost > credit + log(reverse/q)) return false;
        s.flip(e);
        return true;
    }
};

struct Stats {
    uint64_t proposals = 0, accepted = 0, probes = 0, moves = 0;
    uint64_t surgeries = 0, kept = 0, quenches = 0;
    int peak_h = 0, peak_core = 0, peak_e = 0;
    void observe(const State& s) {
        peak_h = max(peak_h, s.h);
        peak_core = max(peak_core, s.core);
        peak_e = max(peak_e, s.energy());
    }
};

struct Descent {
    vector<int64_t> tabu;
    vector<int> penalty, pool;
    unique_ptr<State> before;
    int64_t step = 0, release = 0, last = 0;
    int locked = -1, low;
    explicit Descent(const State& s) : tabu(edges(s.n)), penalty(edges(s.n)), low(s.energy()) {}

    int trigger(State& s, RNG& rng, Stats& stats) {
        int mode = pick(rng, 3);
        if (mode == 0) {
            int best_e = -1, best_h = 0, ties = 0;
            for (const Conflict& b : s.bad) {
                b.each([&](int e, int) {
                    int h = s.hits(e);
                    if (h > best_h) { best_h = h; best_e = e; ties = 1; }
                    else if (h == best_h && !pick(rng, ++ties)) best_e = e;
                });
            }
            if (best_e >= 0) return best_e;
        }
        if (mode == 1) return s.bad[pick(rng,s.energy())].random_edge(rng);
        int e = -1, best = LIMIT+1;
        for (int i = 0; i < 96 && best > 0; ++i) {
            int f = pick(rng, edges(min(s.n,P)));
            if (s.red(f) != s.seed->red(f)) continue;
            ++stats.probes;
            int z = s.created(f, best);
            if (z < best) { best = z; e = f; }
        }
        return e < 0 ? s.bad.front().random_edge(rng) : e;
    }
    int choose(State& s, const Config& cfg, RNG& rng, Stats& stats) {
        // Penalties belong to live cliques. Raise on stalls with occasional
        // PAWS smoothing; new cliques enter at unit weight.
        bool bump = step-last >= 12 && step%8 == 0;
        bool smooth = bump && !pick(rng,5);
        int rw = cfg.r6_weight;
        for (Conflict& b : s.bad) {
            if (bump) b.weight = clamp(b.weight + (smooth ? -1 : 1), 1, 24);
            int w = b.weight * (b.k == 6 ? rw : 1);
            b.each([&](int e, int) {
                if (!penalty[e]) pool.push_back(e);
                penalty[e] += w;
            });
        }
        int best = LIMIT, chosen = -1, ties = 0;
        auto consider = [&](int e) {
            if (e == locked && step < release) return;
            int cw = s.red(e) ? 1 : rw;
            int cap = (best + penalty[e] + cw) / cw;
            if (tabu[e] > step) cap = min(cap, low - s.energy() + s.hits(e));
            if (cap <= 0) return;
            ++stats.probes;
            int z = s.created(e, cap);
            if (z >= cap) return;
            int score = z * cw - penalty[e];
            if (score < best) { best = score; ties = 0; }
            if (!pick(rng, ++ties)) chosen = e;
        };
        for (int e : pool) { consider(e); penalty[e] = 0; }
        pool.clear();
        for (int i = 0; i < 48 && best >= 0; ++i) {
            int e;
            if (i%3) {
                const auto& c = s.bad[pick(rng,s.energy())];
                int u = c.v[pick(rng,c.k)], v = pick(rng,s.n-1);
                e = edge(u, v + (v >= u));
            } else e = pick(rng, edges(s.n));
            if (!s.hits(e)) consider(e);
        }
        return chosen;
    }
    void advance(State& s, const Config& cfg, bool surgery, RNG& rng, Stats& stats) {
        if (locked >= 0 && step == release) {
            if (before) {
                if (s.energy() == before->energy() && s.key != before->key) ++stats.kept;
                else {
                    s = move(*before);
                    fill(tabu.begin(), tabu.end(), 0);
                }
                before.reset();
            }
            locked = -1;
            last = step;
            low = s.energy();
        }
        int e;
        if (surgery && locked < 0 && s.energy() <= cfg.surgery_thresh && step-last >= cfg.stuck) {
            before = make_unique<State>(s);
            e = locked = trigger(s,rng,stats);
            release = step + cfg.lock + 1;
            ++stats.surgeries;
        } else e = choose(s,cfg,rng,stats);
        ++step;
        if (e < 0) return;
        s.flip(e);
        ++stats.moves;
        tabu[e] = step + 7 + pick(rng,17);
        if (s.energy() < low) { low = s.energy(); last = step; }
        if (before && s.energy() < before->energy()) {
            before.reset(); // keep the improvement immediately, retaining the hard lock
            ++stats.kept;
        }
    }
};

struct Archive {
    const Config& cfg;
    mutex guard;
    atomic<int> best{LIMIT+1};
    int nr = 0;
    atomic<bool> stop{false};
    vector<Key> saved;
    string tag;
    explicit Archive(const Config& c, const Graph& seed) : cfg(c), tag("N"+to_string(seed.n)) {
        auto dir = cfg.out/"diffused";
        fs::create_directories(dir);
        saved.push_back(seed.key);
        for (auto& f : fs::directory_iterator(dir))
            if (f.path().extension() == ".txt" && f.path().filename().string().starts_with(tag+"_"))
                saved.push_back(Graph::load(f.path()).key);
    }
    void record(const State& s, bool sample = false) {
        int e = s.energy();
        if (e >= best && (!sample || e > cfg.threshold)) return;
        lock_guard lock(guard);
        if (stop) return;
        string name = tag + "_E" + to_string(e);
        if (e < best) {
            auto [r,b] = s.verify();
            check(r == unsigned(s.nr) && r+b == unsigned(e), "Checkpoint parity failure");
            if (!e) {
                s.save(cfg.out/("FOUND_"+name+".txt"));
                stop = true;
                cout << "FOUND_ZERO_CONFLICT " << tag << " R6=0 B8=0" << endl;
            }
            s.save(cfg.out/("best_"+name+".txt"));
            nr = s.nr;
            best = e;
            cout << "BEST " << tag << " E=" << e << " R6=" << r << " B8=" << b
                 << " H_seed=" << s.h << " H_core=" << s.core << " red=" << s.reds << endl;
        }
        if (!sample || e > cfg.threshold || !e) return;
        for (auto i = saved.rbegin(); i != saved.rend(); ++i)
            if (hamming(*i,s.key,edges(s.n),cfg.distance) < cfg.distance) return;
        auto file = cfg.out/"diffused"/(name+"_"+to_string(saved.size())+".txt");
        s.save(file);
        saved.push_back(s.key);
    }
};

struct Replica {
    Temperature temp;
    RNG rng, local;
    unique_ptr<State> state, copy;
    unique_ptr<Descent> descent;
    Stats stats;
    int64_t attempts = 0, swaps = 0;
    Clock::time_point sampled{};
    Replica(Temperature t, uint64_t seed, unique_ptr<State> s)
        : temp(t), rng(seed), local(~seed), state(move(s)) { stats.observe(*state); }
};

struct Run {
    const Config& cfg;
    Graph seed;
    Archive archive;
    RNG rng;
    vector<Replica> slots;
    unique_ptr<Kernel> kernel;
    atomic<int> next{0};
    Clock::time_point start, deadline, report_at;
    uint64_t epoch = 0;
    bool done = false;
    exception_ptr failure;
    mutex failure_mutex;

    Run(const Config& c, Graph g) : cfg(c), seed(move(g)), archive(cfg,seed), rng(cfg.seed) {
        vector<fs::path> paths;
        if (!cfg.dir.empty()) {
            for (auto& f : fs::directory_iterator(cfg.dir))
                if (f.is_regular_file() && f.path().extension() == ".txt") paths.push_back(f.path());
            check(!paths.empty(), "No matrix files in seed directory");
            sort(paths.begin(), paths.end());
            shuffle(paths.begin(), paths.end(), rng);
        }
        for (int i = 0; i < cfg.replicas && !archive.stop; ++i) {
            Graph initial = seed;
            if (i && !paths.empty()) {
                initial = Graph::load(paths[(i-1)%paths.size()]);
                initial.extend(seed.n,cfg.init_red,rng);
            }
            auto s = make_unique<State>(initial,seed);
            if (i && paths.empty()) {
                for (int tries = 0, left = 1+pick(rng,5); tries < 512 && left; ++tries) {
                    int e = pick(rng,edges(seed.n));
                    if (!s->hits(e) && !s->created(e,1)) { s->flip(e); --left; }
                }
            }
            archive.record(*s,true);
            if (!i && cfg.pt() && !archive.stop) kernel = make_unique<Kernel>(*s);
            slots.emplace_back(ladder(cfg,i),rng(),move(s));
            auto& r = slots.back();
            if (!cfg.pt()) r.descent = make_unique<Descent>(*r.state);
        }
    }
    bool halted() const { return archive.stop || Clock::now() >= deadline; }
    void batch(int i) {
        auto& r = slots[i];
        State& s = *r.state;
        auto& a = r.stats;
        if (cfg.pt()) {
            for (int j = 0; j < cfg.batch; ++j) {
                if (archive.stop || (!(j%64) && halted())) return;
                ++a.proposals;
                if (kernel->step(s,r.temp,r.rng)) {
                    ++a.accepted;
                    a.observe(s);
                    archive.record(s);
                    if (cfg.mode == "hybrid" && i < 2 && !r.copy && s.energy() <= cfg.quench_thresh && s.energy()) {
                        r.copy = make_unique<State>(s);
                        r.descent = make_unique<Descent>(s);
                        ++a.quenches;
                    }
                }
            }
        }
        // Quench a private copy in small slices on the existing worker pool.
        if (r.descent) {
            auto& work = cfg.pt() ? *r.copy : s;
            int steps = cfg.pt() ? 8 : 32;
            for (int j = 0; j < steps && !halted(); ++j) {
                r.descent->advance(work,cfg,cfg.mode != "tabu",r.local,a);
                if (!cfg.pt()) a.observe(work);
                archive.record(work);
            }
            if (r.copy && r.descent->step >= int64_t(cfg.stuck)*2 + cfg.lock + 2 && r.descent->locked < 0) {
                archive.record(work,true);
                r.copy.reset();
                r.descent.reset();
            }
        }
        auto now = Clock::now();
        if (now >= r.sampled) {
            archive.record(s,true);
            r.sampled = now + chrono::seconds(1);
        }
    }
    void report(Clock::time_point now) const {
        double seconds = max(1e-9,chrono::duration<double>(now-start).count());
        uint64_t tries = 0, flips = 0, probes = 0, moves = 0, ops = 0, kept = 0, quenches = 0;
        for (auto& r : slots) {
            auto& a = r.stats;
            tries += a.proposals; flips += a.accepted; probes += a.probes; moves += a.moves;
            ops += a.surgeries; kept += a.kept; quenches += a.quenches;
        }
        cout << fixed << setprecision(3) << "STATUS sec=" << seconds << " best_E=" << archive.best
             << " R6=" << archive.nr << " B8=" << archive.best-archive.nr
             << " proposals/s=" << (tries+probes)/seconds << " flips/s=" << (flips+moves)/seconds
             << " pt_proposals/s=" << tries/seconds << " pt_flips/s=" << flips/seconds
             << " pt_proposals=" << tries << " pt_flips=" << flips << " tabu_probes=" << probes
             << " tabu_moves=" << moves << " quenches=" << quenches << " kept/surgeries=" << kept << '/' << ops
             << " diffused=" << archive.saved.size()-1
             << " slots[E,T,T_core,H_seed,H_core,red,max_H,max_core,max_E]=";
        for (auto& r : slots) {
            const State& s = *r.state;
            cout << '[' << s.energy() << ',' << (cfg.pt()?r.temp.t:0) << ',' << (cfg.pt()?r.temp.defect:0)
                 << ',' << s.h << ',' << s.core << ',' << s.reds << ',' << r.stats.peak_h
                 << ',' << r.stats.peak_core << ',' << r.stats.peak_e << ']';
        }
        if (cfg.pt()) {
            cout << " swaps=";
            for (int i = 0; i+1 < cfg.replicas; ++i) {
                auto& r = slots[i];
                if (i) cout << ',';
                cout << r.swaps << '/' << r.attempts << '(' << double(r.swaps)/max<int64_t>(1,r.attempts) << ')';
            }
        }
        cout << endl;
    }
    void fail() {
        lock_guard lock(failure_mutex);
        if (!failure) failure = current_exception();
        archive.stop = true;
    }
    void finish_epoch() noexcept {
        try {
            auto now = Clock::now();
            done = halted();
            if (cfg.pt() && !done) {
                for (int i = epoch%2; i+1 < cfg.replicas; i += 2) {
                    auto& a = slots[i];
                    auto& b = slots[i+1];
                    ++a.attempts;
                    a.swaps += exchange(a.state,b.state,a.temp,b.temp,rng);
                    a.stats.observe(*a.state); b.stats.observe(*b.state);
                }
            }
            ++epoch;
            if (done || now >= report_at) {
                report(now);
                report_at = now + chrono::seconds(cfg.report);
            }
            next = 0;
        } catch (...) { fail(); done = true; }
    }
    void execute() {
        if (archive.stop) return;
        int workers = min(cfg.threads,cfg.replicas);
        unsigned cpus = thread::hardware_concurrency();
        if (cpus) workers = min(workers,int(cpus));
        cout << "START N=" << seed.n << " mode=" << cfg.mode << " threads=" << workers
             << " replicas=" << cfg.replicas << " seed=" << cfg.seed << " batch=" << cfg.batch
             << " cheap=" << (kernel ? kernel->cheap.size() : 0) << endl;
        start = Clock::now();
        deadline = cfg.seconds ? start + chrono::seconds(cfg.seconds) : Clock::time_point::max();
        report_at = start + chrono::seconds(cfg.report);
        barrier sync(workers, [this]() noexcept { finish_epoch(); });
        auto worker = [&] {
            do {
                try {
                    for (int i; !halted() && (i = next++) < cfg.replicas;) batch(i);
                } catch (...) { fail(); }
                sync.arrive_and_wait();
            } while (!done);
        };
        vector<jthread> pool;
        try {
            for (int i = 1; i < workers; ++i) pool.emplace_back(worker);
        } catch (...) {
            fail();
            for (int i = int(pool.size())+1; i < workers; ++i) sync.arrive_and_drop();
        }
        worker();
        pool.clear();
        if (failure) rethrow_exception(failure);
        for (auto& r : slots) {
            auto [red,blue] = r.state->verify();
            check(red == unsigned(r.state->nr) && red+blue == unsigned(r.state->energy()), "Final parity failure");
        }
        cout << "VERIFIED replicas=" << slots.size() << endl;
    }
};

static void audit(const State& s, bool deep = false) {
    auto [r,b] = s.verify();
    check(r == unsigned(s.nr) && r+b == unsigned(s.energy()), "Full recount mismatch");
    if (!deep) return;
    vector<int> hits(edges(s.n)), soft_hits(edges(s.n));
    int soft = 0, core = 0, reds = 0;
    for (int id = 0; id < s.energy(); ++id) {
        auto& c = s.bad[id];
        bool changed = false;
        c.each([&](int e, int j) {
            check(s.member[e].at(c.back[j]) == id*32+j, "Bad incidence link");
            check(s.red(e) == (c.k == 6), "Invalid clique");
            changed |= e < edges(P) && s.red(e) != s.seed->red(e);
            ++hits[e];
        });
        if (changed) c.each([&](int e, int) { ++soft_hits[e]; });
        soft += changed;
    }
    for (int e = 0; e < edges(s.n); ++e) {
        core += e < edges(P) && s.red(e) != s.seed->red(e);
        reds += s.red(e);
        check(hits[e] == s.hits(e), "Incorrect hit count");
    }
    check(soft == s.soft && soft_hits == s.soft_hits, "Defect bookkeeping mismatch");
    check(reds == s.reds && core == s.core && hamming(s.key,s.seed->key,edges(s.n)) == s.h, "Distance mismatch");
}

static void self_test() {
    RNG rng(20261217);
    Graph g = Graph::load(seed135);
    auto a = make_unique<State>(g,g), b = make_unique<State>(g,g);
    check(g.n == 135 && a->energy() == 1, "Wrong 135 seed");
    int counts[3]{}, swaps = 0, peak = 0;
    Temperature t{.6,13};
    for (int i = 0; i < 512; ++i) {
        State& s = *a;
        int e = pick(rng, edges(g.n));
        auto [u,v] = ends_of[e];
        ++counts[(u>=P)+(v>=P)];
        if (i%64 == 0) {
            for (int f = 0; f < edges(g.n); ++f) {
                int cap = 1+pick(rng,200);
                check(s.created(f,cap) == int(s.through(f,!s.red(f),cap)), "Stale capped count");
                check(s.created(f,LIMIT) == int(s.through(f,!s.red(f),LIMIT)), "Stale exact count");
            }
        }
        int z = 0;
        double cost = Kernel::creation_cost(s,e,t,1e8,z);
        int expected = s.energy()-s.hits(e)+s.created(e,LIMIT);
        double value = t.cost(s)-t.cost(s.hits(e),s.soft_hits[e])+cost;
        s.flip(e);
        check(expected == s.energy() && z == s.hits(e), "Delta mismatch");
        check(abs(value-t.cost(s)) < 1e-8, "Tempered delta mismatch");
        peak = max(peak,s.energy());
        audit(s,i%32 == 0);
        if (i%4 == 0) swaps += exchange(a,b,t,{.6001,13.01},rng);
    }
    audit(*a,true); audit(*b,true);
    check(swaps && counts[0] && counts[1] && counts[2] && peak > 10000, "Incomplete flip coverage");
    cout << "PASS 512 flips core/cross/tail=" << counts[0] << '/' << counts[1] << '/' << counts[2]
         << " peak_E=" << peak << " swaps=" << swaps << " all-edge cache, tempered costs, incidence" << endl;

    Config c;
    c.stuck = 1; c.lock = 400;
    State s(g,g);
    Descent d(s);
    Stats stats;
    d.step = 1;
    d.advance(s,c,true,rng,stats);
    int f = d.locked;
    check(f >= 0 && s.red(f) != g.red(f), "Trigger missing");
    for (int i = 0; i < c.lock; ++i) {
        d.advance(s,c,true,rng,stats);
        check(s.red(f) != g.red(f), "Early surgery reversal");
        if (!(i%40)) audit(s,true);
    }
    d.advance(s,c,true,rng,stats);
    check(d.locked < 0 && !d.before, "Surgery failed to close");
    audit(s,true);
    cout << "PASS locked surgery L=400 kept=" << stats.kept << endl;

    Graph control = Graph::load(seed134);
    State planted(control,control);
    check(control.n == 134 && !planted.energy(), "Wrong 134 control");
    audit(planted);
    for (int i = 0; i < 5; ++i) {
        int e;
        do e = pick(rng,edges(control.n)); while (planted.red(e) != control.red(e));
        planted.flip(e);
    }
    int start = planted.energy();
    check(start > 0, "Empty planted instance");
    Descent repair(planted);
    for (int i = 0; i < 500 && planted.energy(); ++i) repair.advance(planted,c,false,rng,stats);
    audit(planted,true);
    check(!planted.energy(), "Planted repair failed");
    cout << "PASS N=134 planted=5 E=" << start << "->0 steps=" << repair.step << endl;
    g.extend(136,c.init_red,rng);
    State extended(g,g);
    check(extended.n == 136, "Wrong extension size");
    audit(extended,true);
    cout << "PASS N=136 E=" << extended.energy() << " R6=" << extended.nr
         << " B8=" << extended.energy()-extended.nr << "\nALL SELF-TESTS PASS" << endl;
}

int main(int argc, char** argv) {
    try {
        Config c = parse(argc,argv);
        if (c.test) self_test();
        else {
            auto g = Graph::load(c.input);
            RNG rng(~c.seed);
            if (c.target) g.extend(c.target,c.init_red,rng);
            Run(c,move(g)).execute();
        }
    } catch (const exception& e) {
        cerr << "ERROR " << e.what() << endl;
        return 1;
    }
}
