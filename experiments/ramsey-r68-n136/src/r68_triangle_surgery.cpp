// Clean-room R(6,8) triangle surgery. Matrix, bitsets and capped move
// cache adapted from r68_diffusive_pt.cpp. Red edges are 1, blue are 0.
#include <algorithm>
#include <array>
#include <atomic>
#include <cadical.hpp>
#include <sstream>
#include <cstdint>
#include <bit>
#include <charconv>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <mutex>
#include <random>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using namespace std;
namespace fs = filesystem;
using Clock = chrono::steady_clock;
using RNG = mt19937_64;
using Count = int64_t;
constexpr int N = 192, P = 101;
constexpr Count INF = INT64_MAX/4;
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
static Count count_k(const BS* adj, BS cand, Count cap = INF) {
    Count sum = 0;
    // Dense inputs can have trillions of conflicts. Branch on a missing
    // adjacency first, and count a complete candidate set combinatorially.
    if constexpr (K >= 4) {
        int n = cand.count();
        if (n >= 24) {
            int pivot = -1, least = n-1, sparse = 0;
            for (BS b = cand; b.any();) {
                int v = b.pop(), d = (cand & adj[v]).count();
                if (d < least) { least = d; pivot = v; }
                // Three partly recolored stars can still leave a complete base.
                if (d < n*4/5 && ++sparse > 3) break;
            }
            if (pivot < 0) {
                Count ways = 1;
                for (int j = 1; j <= K; ++j) ways = ways*(n-j+1)/j;
                return min(cap,ways);
            }
            if (sparse <= 3) {
                cand.reset(pivot);
                sum = count_k<K-1>(adj, cand & adj[pivot], cap);
                if (sum == cap) return cap;
                return sum + count_k<K>(adj, cand, cap-sum);
            }
        }
    }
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

struct Graph {
    int n = 0;
    BS adj[2][N]{};
    Key key{};
    bool red(int e) const { return (key[e/64] >> (e%64)) & 1; }
    void paint(int e, bool r) {
        auto [u,v] = ends_of[e];
        if (r != red(e)) {
            key[e/64] ^= 1ULL << (e%64);
        }
        adj[r][u].set(v); adj[r][v].set(u);
        adj[!r][u].reset(v); adj[!r][v].reset(u);
    }
    BS vertices() const {
        BS all;
        for (int i = 0; i < n; ++i) all.set(i);
        return all;
    }
    pair<Count,Count> verify() const {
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
    Count through(int e, bool r, Count cap = INF) const {
        auto [u,v] = ends_of[e];
        auto a = adj[r];
        BS b = a[u] & a[v];
        return r ? count_k<4>(a, b, cap) : count_k<6>(a, b, cap);
    }
};

struct Target {
    BS rows;
    array<int,3> link{};
    Target() = default;
    Target(int a, int b, int c) : link{edge(a,b),edge(a,c),edge(b,c)} {
        rows.set(a); rows.set(b); rows.set(c);
    }
    bool blue(const Graph& g) const {
        return rows.any() && !g.red(link[0]) && !g.red(link[1]) && !g.red(link[2]);
    }
    BS common(const Graph& g) const {
        if (!rows.any()) return {};
        BS core{~0ULL,(1ULL << (P-64))-1,0};
        for (BS b = rows; b.any();) core = core & g.adj[0][b.pop()];
        return core;
    }
    Count recount(const Graph& g) const { return count_k<5>(g.adj[0], common(g)); }

    // Only a spoke admitting/removing one common vertex, or an edge
    // internal to the common set, can affect the core count.
    Count delta(const Graph& g, BS common, int e) const {
        auto [u,v] = ends_of[e];
        if (rows.test(v)) swap(u,v);
        Count z = 0;
        if (rows.test(u)) {
            if (v >= P || rows.test(v) || (g.adj[0][v] & rows).count() != 3-g.red(e)) return 0;
            z = count_k<4>(g.adj[0], common & g.adj[0][v]);
        } else if (common.test(u) && common.test(v)) {
            z = count_k<3>(g.adj[0], common & g.adj[0][u] & g.adj[0][v]);
        }
        return g.red(e) ? z : -z;
    }
};

struct Bad : Clique { int weight = 1; };

struct State : Graph {
    Target target;
    BS common, valid[N]{};
    Count b5, total[2]{};
    vector<Count> cached;
    vector<int> hits;
    vector<Bad> bad;
    static constexpr int limit = 8192;
    Count energy() const { return total[0]+total[1]; }
    bool sampled() const { return energy() > limit; }

    State(const Graph& g, Target t) : Graph(g), target(t), common(t.common(g)),
        b5(t.recount(g)), cached(edges(n)), hits(edges(n)) {
        rebuild();
    }
    void add(const Clique& c) {
        bad.push_back(Bad{c});
        c.each([&](int e, int) { ++hits[e]; });
    }
    void rebuild() {
        bad.clear();
        fill(hits.begin(), hits.end(), 0);
        auto insert = [&](const Clique& c) { add(c); return int(bad.size()) <= limit; };
        for (int r : {1,0}) {
            Clique c{r ? 6 : 8};
            int start = bad.size();
            if (!enumerate(adj[r],vertices(),c,0,insert)) {
                auto [red,blue] = verify();
                total[1] = red; total[0] = blue;
                return;
            }
            total[r] = bad.size()-start;
        }
    }
    Count created(int e, Count cap) {
        auto [u,v] = ends_of[e];
        if (valid[u].test(v)) {
            Count z = cached[e];
            if (z >= 0) return min(z,cap);
            if (-z >= cap) return cap;
        }
        Count z = through(e,!red(e),cap);
        valid[u].set(v);
        cached[e] = z == cap ? -z : z;
        return z;
    }
    Count removed(int e) const { return sampled() ? through(e,red(e)) : hits[e]; }
    void flip(int e) {
        auto [u,v] = ends_of[e];
        bool r = !red(e), dense = sampled();
        Count old = removed(e), gain = created(e,INF);
        b5 += target.delta(*this,common,e);
        // Invalidate both stars and disjoint edges inside either common neighborhood.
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
        cached[e] = old;
        valid[u].set(v);
        paint(e,r);
        common = target.common(*this);
        total[!r] -= old;
        total[r] += gain;
        if (dense || sampled()) {
            if (!sampled()) { rebuild(); return; }
            // Only a sample is needed to propose moves. Totals and accepted
            // deltas are always exact, even when the incidence list won't fit.
            bad.clear();
            fill(hits.begin(),hits.end(),0);
            for (int color : {1,0}) {
                Clique c{color ? 6 : 8};
                int left = 64;
                auto insert = [&](const Clique& q) { add(q); return --left > 0; };
                if (total[color]) enumerate(adj[color],vertices(),c,0,insert);
            }
            return;
        }
        if (old) erase_if(bad,[&](const Bad& c) {
            if (c.k != (r ? 8 : 6)) return false;
            BS mask;
            for (int i = 0; i < c.k; ++i) mask.set(c.v[i]);
            if (!mask.test(u) || !mask.test(v)) return false;
            c.each([&](int f, int) { --hits[f]; });
            return true;
        });
        if (gain) {
            Clique c{r ? 6 : 8};
            c.v[0] = u; c.v[1] = v;
            auto insert = [&](const Clique& q) { add(q); return true; };
            enumerate(adj[r],adj[r][u] & adj[r][v],c,2,insert);
        }
    }
    void audit() const {
        auto [r,b] = verify();
        check(r == total[1] && b == total[0] && r+b == energy(), "R6/B8 parity failure");
        check(b5 == target.recount(*this), "B5_core parity failure");
        check(sampled() || Count(bad.size()) == energy(), "Conflict list parity failure");
    }
};

struct Config {
    string mode = "triangle", input;
    fs::path out;
    vector<int> triple, lock_triple, rows, pair;
    int threads = 1, seconds = -1, grace = 1200, weight = 3, restart = 24000, r6w = 1;
    int per_solve = 120, flips = -1;
    uint64_t seed = 68;
    bool test = false;
};

template<class T = int>
static T number(const string& s) {
    T x{};
    auto [p,err] = from_chars(s.data(),s.data()+s.size(),x);
    check(err == errc{} && p == s.data()+s.size() && x >= 0,"Invalid number: "+s);
    return x;
}
static vector<int> labels(const string& s) {
    vector<int> out;
    istringstream stream(s);
    check(!s.empty() && s.back()!=',',"Invalid vertex list");
    for (string part; getline(stream,part,',');) {
        int v = number(part);
        check(v < N && find(out.begin(),out.end(),v)==out.end(),"Invalid or duplicate vertex: "+part);
        out.push_back(v);
    }
    return out;
}
static Config parse(int argc, char** argv) {
    Config c;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--self-test") { c.test = true; continue; }
        if (a == "--help") {
            cout << "r68_triangle_surgery --mode triangle|sat-ext --input FILE --outdir DIR\n"
                 << "  --threads T --seconds S (0 unlimited) --seed SEED | --self-test\n"
                 << "  triangle: --triple u,v,w [--lock-triple a,b,c] [--extra-rows a,b,c] [--b5-weight 3]\n"
                 << "            [--r6-weight 1] [--grace-steps 1200] [--restart-steps 24000] (0 disables restart)\n"
                 << "  sat-ext:  [--rows a,b,...] in addition to 135 [--force-blue-pair a,b]\n"
                 << "            [--time-per-solve 120] [--max-flips D] from input or seeded extension\n";
            exit(0);
        }
        check(++i < argc,"Missing value for "+a);
        string v = argv[i];
        if (a == "--input") c.input = v;
        else if (a == "--outdir") c.out = v;
        else if (a == "--mode") c.mode = v;
        else if (a == "--seed") c.seed = number<uint64_t>(v);
        else if (a == "--triple") c.triple = labels(v);
        else if (a == "--lock-triple") c.lock_triple = labels(v);
        else if (a == "--extra-rows" || a == "--rows") c.rows = labels(v);
        else if (a == "--force-blue-pair") c.pair = labels(v);
        else if (a == "--seconds") c.seconds = number(v);
        else if (a == "--threads") c.threads = number(v);
        else if (a == "--grace-steps") c.grace = number(v);
        else if (a == "--b5-weight") c.weight = number(v);
        else if (a == "--r6-weight") c.r6w = number(v);
        else if (a == "--restart-steps") c.restart = number(v);
        else if (a == "--time-per-solve") c.per_solve = number(v);
        else if (a == "--max-flips") c.flips = number(v);
        else throw runtime_error("Unknown flag "+a);
    }
    if (c.test) return c;
    check(c.threads && c.threads <= 256 && c.per_solve && c.weight && c.weight <= 1000000 && c.r6w >= 1 && c.r6w <= 16,
          "Expected 1..256 threads, positive solve time, weight 1..1000000 and r6-weight 1..16");
    check(!c.out.empty(),"Specify --outdir");
    if (c.mode == "triangle") {
        check(c.triple.size()==3 && c.pair.empty() && (c.lock_triple.empty() || c.lock_triple.size()==3),
              "Specify --triple u,v,w (and optional --lock-triple a,b,c) in triangle mode");
    } else {
        check(c.mode == "sat-ext" && c.triple.empty() && (c.pair.empty() || c.pair.size()==2),
              "Expected sat-ext [--force-blue-pair a,b] or triangle --triple u,v,w");
        if (c.input.empty()) c.input = "witness_n135_r68_cleanroom.txt";
    }
    check(!c.input.empty(),"Specify --input");
    if (c.seconds < 0) c.seconds = c.mode=="sat-ext" ? c.per_solve : 30;
    return c;
}

struct Archive {
    const Config& cfg;
    mutex guard;
    atomic<bool> stop{false};
    atomic<Count> best{INF};
    atomic<Count> zero_best{INF};
    Clock::time_point start = Clock::now(), end;
    explicit Archive(const Config& c) : cfg(c), end(c.seconds ? start+chrono::seconds(c.seconds)
                                                          : Clock::time_point::max()) {
        fs::create_directories(c.out);
    }
    double elapsed() const { return chrono::duration<double>(Clock::now()-start).count(); }
    bool done() const { return stop || Clock::now() >= end; }
    void record(const State& s, int tid, bool checkpoint = false) {
        Count e = s.energy();
        bool zero = !s.b5 && s.target.blue(s);
        if (!checkpoint && e >= best && (!zero || e >= zero_best)) return;
        lock_guard lock(guard);
        checkpoint |= zero && e < zero_best;
        if (stop || (!checkpoint && e >= best)) return;
        s.audit();
        string name = "N"+to_string(s.n)+"_E"+to_string(e)+".txt";
        if (!e) {
            s.save(cfg.out/("FOUND_"+name));
            stop = true;
            cout << "FOUND_ZERO_CONFLICT N=" << s.n << " R6=0 B8=0" << endl;
        }
        auto report = [&] {
            cout << " E=" << e << " R6=" << s.total[1] << " B8=" << s.total[0]
                 << " common_blue_core=" << s.common.count() << " t=" << tid
                 << " sec=" << elapsed() << endl;
        };
        if (checkpoint) {
            check(s.target.blue(s) && !s.b5,"Invalid zero-B5 checkpoint");
            s.save(cfg.out/("zero_b5_E"+to_string(e)+"_t"+to_string(tid)+".txt"));
            if (e < zero_best) zero_best = e;
            cout << "ZERO_B5 B5_core=0";
            report();
        }
        if (e < best) {
            s.save(cfg.out/("best_"+name));
            best = e;
            cout << "BEST";
            if (s.target.rows.any()) cout << " B5_core=" << s.b5 << " triangle_blue=" << s.target.blue(s);
            report();
        }
    }
};

struct Stats {
    Count probes = 0, flips = 0, starts = 0, zeros = 0, surgeries = 0;
    Count min_b5 = INF, last_b5 = INF, blue_best = INF;
};

struct Search {
    const Config& cfg;
    RNG& rng;
    Stats& stats;
    vector<Count> tabu, penalty;
    vector<int> pool;
    BS expanded, keep;
    Clock::time_point deadline = Clock::time_point::max();
    Count step = 0, last = 0, low = INF, unlock = INF, release = 0;
    int locked = -1, jitter;
    unique_ptr<State> before;

    Search(const Config& c, RNG& gen, Stats& st, const State& s)
        : cfg(c), rng(gen), stats(st), tabu(edges(s.n)), penalty(edges(s.n)), expanded(s.target.rows),
          jitter(pick(rng,6)) {
        for (int v : cfg.rows) expanded.set(v);
        for (int v : cfg.lock_triple) keep.set(v);
    }

    bool is_kept(int e) const {
        auto [u,v] = ends_of[e];
        return keep.test(u) && keep.test(v);
    }

    int choose(State& s) {
        bool dissolve = unlock == INF, force = dissolve && step >= 96;
        BS rows = step < 16 ? s.target.rows : expanded;
        bool restrict_rows = dissolve && step < 48;
        bool bump = step-last >= 12 && step%8 == 0;
        int change = bump ? (pick(rng,5) ? 1 : -1) : 0;
        for (Bad& c : s.bad) {
            if (bump) c.weight = clamp(c.weight+change,1,24);
            Count cw = c.weight * (c.k == 6 ? cfg.r6w : 1);
            c.each([&](int e, int) {
                if (!penalty[e]) pool.push_back(e);
                penalty[e] += cw;
            });
        }
        Count weight = dissolve ? Count(cfg.weight) << min<Count>(step/16,6) : 0;
        Count best = INF;
        int move = -1, ties = 0;
        auto consider = [&](int e) {
            if (s.sampled() && Clock::now() >= deadline) return;
            auto [u,v] = ends_of[e];
            if (e == locked || is_kept(e) || (restrict_rows && !rows.test(u) && !rows.test(v))) return;
            if (step < unlock && s.target.rows.test(u) && s.target.rows.test(v)) return;
            Count d = step < unlock ? s.target.delta(s,s.common,e) : 0;
            if ((force && d >= 0) || (!dissolve && d > 0)) return;
            Count credit = penalty[e] - weight*d;
            if (dissolve && jitter) credit += pick(rng,1+jitter);
            if (s.sampled()) credit += (s.removed(e)-s.hits[e]) * (s.red(e) ? cfg.r6w : 1);
            Count cw = s.red(e) ? 1 : cfg.r6w;
            Count cap = best == INF ? INF : (best + credit < 0 ? 0 : (best + credit) / cw + 1);
            if (!force && tabu[e] > step) cap = min(cap,low-s.energy()+s.removed(e));
            if (cap <= 0) return;
            ++stats.probes;
            Count z = s.created(e,cap);
            if (z >= cap) return;
            Count score = z*cw - credit;
            if (score < best) { best = score; ties = 0; }
            if (!pick(rng,++ties)) move = e;
        };
        if (force || (dissolve && s.sampled())) {
            // Every surviving K5 has a spoke whose deletion removes it.
            for (BS b = s.common; b.any();) {
                int v = b.pop();
                for (BS a = s.target.rows; a.any();) consider(edge(a.pop(),v));
            }
        }
        if (!force) for (int e : pool) consider(e);
        for (int e : pool) penalty[e] = 0;
        pool.clear();
        for (int i = 0; !force && i < 48 && best >= 0; ++i) {
            int e;
            if (i%3) {
                auto& c = s.bad[pick(rng,s.bad.size())];
                int u = c.v[pick(rng,c.k)], v = pick(rng,s.n-1);
                e = edge(u,v+(v>=u));
            } else e = pick(rng,edges(s.n));
            if (!s.hits[e]) consider(e);
        }
        return move;
    }

    void advance(State& s) {
        if (locked >= 0 && step == release) {
            if (before && s.energy() > before->energy()) {
                s = move(*before);
                fill(tabu.begin(),tabu.end(),0);
            }
            before.reset();
            locked = -1;
            last = step;
        }
        int e = -1;
        if (unlock < INF && locked < 0 && step-last >= 120 && s.energy() <= 150 && !s.bad.empty()) {
            auto ok = [&](int f) {
                if (is_kept(f)) return false;
                if (step < unlock) {
                    auto [u,v] = ends_of[f];
                    if (s.target.rows.test(u) && s.target.rows.test(v)) return false;
                    if (s.target.delta(s,s.common,f) > 0) return false;
                }
                return true;
            };
            bool greedy = pick(rng,2);
            for (int i = 0; i < 32; ++i) {
                int f = s.bad[pick(rng,s.bad.size())].random_edge(rng);
                if (!ok(f)) continue;
                if (e < 0 || (greedy && s.hits[f] > s.hits[e])) e = f;
                if (!greedy) break;
            }
            if (e >= 0) {
                before = make_unique<State>(s);
                locked = e;
                release = step+1+400+pick(rng,1001);
                ++stats.surgeries;
            }
        }
        if (e < 0) e = choose(s);
        ++step;
        if (e < 0) return;
        s.flip(e);
        ++stats.flips;
        tabu[e] = step+5+pick(rng,15);
        if (s.energy() < low) { low = s.energy(); last = step; }
        if (before && s.energy() < before->energy()) before.reset();
    }
};

static void triangle(const State& initial, Archive& ar, int tid, RNG& rng, Stats& stats) {
    const auto& c = ar.cfg;
    while (!ar.done()) {
        State s = initial;
        Search search(c,rng,stats,s);
        search.deadline = ar.end;
        ++stats.starts;
        search.low = s.energy();
        bool was_zero = false;
        Target keep_t;
        if (c.lock_triple.size() == 3) keep_t = Target(c.lock_triple[0],c.lock_triple[1],c.lock_triple[2]);
        do {
            bool blue = s.target.blue(s);
            check(search.step >= search.unlock || blue,"Triangle lock broken");
            check(!keep_t.rows.any() || keep_t.blue(s),"Secondary blue triangle lock broken");
            bool hit = search.unlock == INF && !s.b5;
            if (hit) {
                ++stats.zeros;
                search.unlock = search.step+c.grace;
                search.last = search.step;
                search.low = s.energy();
            }
            stats.last_b5 = s.b5;
            if (blue) {
                stats.min_b5 = min(stats.min_b5,s.b5);
                stats.blue_best = min(stats.blue_best,s.energy());
            }
            bool zero = blue && !s.b5;
            ar.record(s,tid,zero && !was_zero);
            was_zero = zero;
            if (ar.done() || (c.restart && search.step >= search.unlock+c.restart)) break;
            search.advance(s);
        } while (true);
        s.audit();
    }
}

static Graph extend(Graph g, const Target& t, RNG& rng) {
    // Make one reproducible incumbent for the Hamming ball on all workers.
    // The existing 135 rows retain their colors on every old edge.
    int v = g.n++;
    Graph best;
    Count low = INF;
    vector<int> row;
    for (int u = 0; u < v; ++u) row.push_back(edge(u,v));
    for (int trial = 0; trial < 6; ++trial) {
        shuffle(row.begin(),row.end(),rng);
        int model = pick(rng,v);
        for (int e : row) {
            int u = ends_of[e].u;
            bool r = trial < 3 ? pick(rng,1000)<435 : u==model || g.adj[1][model].test(u);
            g.paint(e,r && !t.rows.test(u));
        }
        for (int e : row) {
            if (t.rows.test(ends_of[e].u)) continue;
            bool r = g.red(e);
            Count old = g.through(e,r);
            if (old && g.through(e,!r,old) < old) g.paint(e,!r);
        }
        Count z = count_k<5>(g.adj[1],g.adj[1][v]) + count_k<7>(g.adj[0],g.adj[0][v]);
        if (z < low) { low = z; best = g; }
        if (!low) break;
    }
    // Polish the new row before fixing the center of the Hamming ball.
    State s(best,t);
    low = s.energy();
    int until[N]{};
    for (int step = 0; step < 192 && low; ++step) {
        Count delta = INF;
        int move = -1, ties = 0;
        for (int e : row) {
            int u = ends_of[e].u;
            if (t.rows.test(u) || step < until[u]) continue;
            Count old = s.removed(e), cap = delta+old+1;
            if (cap <= 0) continue;
            Count d = s.created(e,cap)-old;
            if (d > delta) continue;
            if (d < delta) { delta = d; ties = 0; }
            if (!pick(rng,++ties)) move = e;
        }
        if (move < 0) break;
        s.flip(move);
        until[ends_of[move].u] = step+4+pick(rng,8);
        if (s.energy() < low) { low = s.energy(); best = s; }
    }
    return best;
}

struct Budget : CaDiCaL::Terminator {
    Archive& ar;
    Clock::time_point end;
    explicit Budget(Archive& a) : ar(a), end(min(a.end,Clock::now()+chrono::seconds(a.cfg.per_solve))) {}
    bool terminate() override { return ar.stop || Clock::now() >= end; }
};

// s[k,i] is forced true by >= k+1 flips in the first k+i+1 positions.
// Omit prefixes that cannot still overflow, and forbid the (D+1)st flip.
static bool at_most(CaDiCaL::Solver& solver, const vector<int>& lits, int d, Budget& clock) {
    if (d < 0 || d >= int(lits.size())) return true;
    vector<int> prev(lits.size()-d);
    for (int k = 0; k <= d; ++k) {
        int left = 0;
        for (int i = 0; i < int(prev.size()); ++i) {
            if (!(i%512) && clock.terminate()) return false;
            int x = k < d ? solver.declare_one_more_variable() : 0;
            if (left) solver.clause(-left,x);
            if (k) solver.add(-prev[i]);
            solver.add(-lits[k+i]);
            if (x) solver.add(x);
            solver.add(0);
            prev[i] = left = x;
        }
    }
    return true;
}

struct Result {
    string status = "BUILD_TIMEOUT";
    int phases = 0, rounds = 0, cuts = 0;
    Count eager = 0;
};

static Result solve(const Graph& ref, const Graph& guide, BS rows, const Target& t,
                    Archive& ar, int tid, RNG& rng, bool vary) {
    Budget clock(ar);
    Result res;
    CaDiCaL::Solver solver;
    solver.set("quiet",1);
    solver.set("seed",pick(rng,2000000000));
    solver.connect_terminator(&clock);
    vector<int> var(edges(ref.n)), free, changes, active;
    for (BS b = rows; b.any();) active.push_back(b.pop());
    BS base = ref.vertices().without(rows);
    for (int e = 0; e < edges(ref.n); ++e) {
        auto [u,v] = ends_of[e];
        if (!rows.test(u) && !rows.test(v)) continue;
        int x = var[e] = solver.declare_one_more_variable();
        solver.freeze(x);
        bool phase = guide.red(e) ^ (vary && !pick(rng,20));
        solver.phase(phase ? x : -x);
        ++res.phases;
        free.push_back(e);
        changes.push_back(ref.red(e) ? -x : x);
    }
    if (t.rows.any()) {
        solver.clause(-var[t.link[1]]);
        solver.clause(-var[t.link[2]]);
        if (var[t.link[0]] && !ref.red(t.link[0])) solver.clause(-var[t.link[0]]);
    }
    if (!at_most(solver,changes,ar.cfg.flips,clock)) return res;

    // As in row_lns_sat.cpp, forbid every fixed R5/B7 extending by one
    // row and every R4 extending by two. Precut likely B6 pairs as well.
    auto emit = [&](int u, int v, bool r, BS cand) {
        Clique c{(r ? 6 : 8)-(v<0 ? 1 : 2)};
        int sign = r ? -1 : 1;
        auto clause = [&](const Clique& q) {
            if (v >= 0) solver.add(sign*var[edge(u,v)]);
            for (int i = 0; i < q.k; ++i) {
                solver.add(sign*var[edge(u,q.v[i])]);
                if (v >= 0) solver.add(sign*var[edge(v,q.v[i])]);
            }
            solver.add(0);
            return (++res.eager%1024) || !clock.terminate();
        };
        return !clock.terminate() && enumerate(ref.adj[r],cand,c,0,clause);
    };
    for (int u : active) {
        if (!emit(u,-1,true,base) || !emit(u,-1,false,base)) return res;
        for (int v : active) if (v < u) {
            if (!emit(u,v,true,base) ||
                !emit(u,v,false,base & guide.adj[0][u] & guide.adj[0][v])) return res;
        }
    }

    res.status = "TIMEOUT";
    while (!clock.terminate()) {
        int rc = solver.solve();
        if (rc == 20) { res.status = "UNSAT"; break; }
        if (rc != 10) break;
        ++res.rounds;
        Graph g = ref;
        int diff = 0;
        for (int e : free) {
            g.paint(e,solver.val(var[e]) > 0);
            diff += g.red(e) != ref.red(e);
        }
        check(ar.cfg.flips < 0 || diff <= ar.cfg.flips,"SAT exceeded flip bound");
        if (t.rows.any()) {
            check(!g.red(t.link[1]) && !g.red(t.link[2]) && (ref.red(t.link[0]) || t.blue(g)),
                  "SAT violated forced pair");
        }
        State s(g,t);
        ar.record(s,tid,t.blue(s) && !s.b5);
        if (!s.energy()) { res.status = "SAT_E0"; break; }
        for (auto& c : s.bad) {
            c.each([&](int e, int) {
                if (var[e]) solver.add(c.k == 6 ? -var[e] : var[e]);
            });
            solver.add(0);
            ++res.cuts;
        }
    }
    return res;
}

static void sat_ext(const Graph& ref, const Target& t, BS rows, Archive& ar, int tid, RNG& rng) {
    Graph guide = ref;
    int forced = 0;
    if (t.rows.any()) for (int j : {1,2}) {
        forced += guide.red(t.link[j]);
        guide.paint(t.link[j],false);
    }
    if (ar.cfg.flips < 0 || forced <= ar.cfg.flips) {
        State seed(guide,t);
        ar.record(seed,tid,t.blue(guide) && !seed.b5);
    }
    BS fixed = ref.vertices().without(rows);
    if (count_k<6>(ref.adj[1],fixed,1) || count_k<8>(ref.adj[0],fixed,1)) {
        lock_guard lock(ar.guard);
        cout << "SAT t=" << tid << " status=UNSAT_FIXED conflict outside selected rows" << endl;
        return;
    }
    for (int run = 0; !ar.done(); ++run) {
        Result r = solve(ref,guide,rows,t,ar,tid,rng,run || tid);
        lock_guard lock(ar.guard);
        cout << "SAT t=" << tid << " status=" << r.status << " phased=" << r.phases
             << " eager=" << r.eager << " rounds=" << r.rounds << " cuts=" << r.cuts
             << " sec=" << ar.elapsed() << endl;
        if (r.status == "UNSAT" || r.status == "SAT_E0") {
            ar.stop = true;
            return;
        }
    }
}

static void run(const Config& c) {
    Graph g = Graph::load(c.input);
    bool sat = c.mode == "sat-ext";
    Target target;
    BS rows;
    auto validate = [](const vector<int>& list, int n) {
        for (int v : list) check(v<n,"Vertex outside matrix: "+to_string(v));
    };
    if (sat) {
        check(g.n == 135 || g.n == 136,"sat-ext needs N=135 or 136");
        validate(c.pair,135);
        if (!c.pair.empty()) target = Target(c.pair[0],c.pair[1],135);
        rows.set(135);
    } else {
        validate(c.triple,g.n);
        target = Target(c.triple[0],c.triple[1],c.triple[2]);
        for (int e : target.link) g.paint(e,false);
        if (!c.lock_triple.empty()) {
            validate(c.lock_triple,g.n);
            Target keep_t(c.lock_triple[0],c.lock_triple[1],c.lock_triple[2]);
            for (int e : keep_t.link) g.paint(e,false);
        }
    }
    validate(c.rows,sat ? 136 : g.n);
    for (int v : c.rows) rows.set(v);
    Archive ar(c);
    if (sat && g.n == 135) {
        RNG rng(c.seed);
        g = extend(g,target,rng);
    }
    cout << fixed << setprecision(3) << "START mode=" << c.mode << " N=" << g.n
         << " threads=" << c.threads << " seed=" << c.seed;
    unique_ptr<State> initial;
    if (!sat) {
        initial = make_unique<State>(g,target);
        cout << " B5_core=" << initial->b5 << " common_blue_core=" << initial->common.count()
             << " E=" << initial->energy() << " R6=" << initial->total[1] << " B8=" << initial->total[0];
    } else {
        cout << " rows=" << rows.count() << " max_flips=" << c.flips;
        if (target.rows.any()) cout << " pair_blue=" << !g.red(target.link[0]);
    }
    cout << endl;
    vector<Stats> counters(c.threads);
    exception_ptr failure;
    auto worker = [&](int tid) {
        try {
            RNG rng(c.seed+1000003ULL*tid);
            if (sat) sat_ext(g,target,rows,ar,tid,rng);
            else triangle(*initial,ar,tid,rng,counters[tid]);
        } catch (...) {
            lock_guard lock(ar.guard);
            ar.stop = true;
            if (!failure) failure = current_exception();
        }
    };
    vector<jthread> workers;
    try {
        for (int i = 1; i < c.threads; ++i) workers.emplace_back(worker,i);
    } catch (...) { ar.stop = true; throw; }
    worker(0);
    workers.clear();
    if (failure) rethrow_exception(failure);
    double dt = max(1e-9,ar.elapsed());
    cout << "SUMMARY sec=" << dt << " best_E=" << (ar.best == INF ? "none" : to_string(ar.best));
    if (ar.zero_best != INF) cout << " best_zero_checkpoint_E=" << ar.zero_best;
    if (!sat) {
        Stats all;
        for (auto& s : counters) {
            all.flips += s.flips; all.probes += s.probes; all.zeros += s.zeros;
            all.starts += s.starts; all.surgeries += s.surgeries;
            all.min_b5 = min(all.min_b5,s.min_b5);
            all.blue_best = min(all.blue_best,s.blue_best);
        }
        cout << " min_B5_core=" << all.min_b5 << " best_blue_E=" << all.blue_best
             << " starts=" << all.starts << " zeros=" << all.zeros << " surgeries=" << all.surgeries
             << " probes=" << all.probes << " flips=" << all.flips
             << " probes/s=" << all.probes/dt << " flips/s=" << all.flips/dt << " final_B5_core=";
        for (int i = 0; i < c.threads; ++i)
            cout << (i ? "," : "") << (counters[i].starts ? to_string(counters[i].last_b5) : "-");
    }
    cout << endl;
}

static void self_test() {
    Graph g = Graph::load("n136_seg23_lane3_deep3000/best_N136_E17.txt");
    Target t(103,115,126);
    check(g.n==136 && g.verify()==pair<Count,Count>{15,2},"Unexpected E17 fixture");
    for (int e : t.link) g.paint(e,false);
    RNG rng(68);
    State start(g,t), s = start;
    check(s.b5==1047 && s.common.count()==48,"Unexpected core count");
    int types[3]{}, changed = 0;
    for (int i = 0; i < 320; ++i) {
        int e;
        do {
            if (!(i%4)) e = edge(103,pick(rng,P));
            else e = pick(rng,edges(s.n));
        } while (find(t.link.begin(),t.link.end(),e)!=t.link.end());
        auto [u,v] = ends_of[e];
        ++types[(u>=P)+(v>=P)];
        for (int j = 0; j < 8; ++j) {
            int f = pick(rng,edges(s.n));
            Count cap = 1+pick(rng,20);
            check(s.created(f,cap) == s.through(f,!s.red(f),cap),"Stale capped count");
        }
        Count d = s.target.delta(s,s.common,e);
        changed += d!=0;
        Count expected = s.energy()-s.removed(e)+s.created(e,INF);
        s.flip(e);
        check(s.energy()==expected && t.blue(s),"Incorrect delta or triangle unlocked");
        s.audit();
        if (i%32==31) s = start;
    }
    check(types[0] && types[1] && types[2] && changed,"Incomplete mixed flip coverage");
    cout << "PASS 320 mixed flips core/cross/tail=" << types[0] << "/" << types[1] << "/" << types[2]
         << " B5_changes=" << changed << " R6/B8/B5_core/energy parity" << endl;

    Config c;
    c.rows = {111,131,134};
    Stats stats;
    Search search(c,rng,stats,s);
    search.low = s.energy();
    while (s.b5 && search.step < 200) {
        search.advance(s);
        check(t.blue(s),"Stage 1 lock failure");
        s.audit();
    }
    check(!s.b5,"Stage 1 failed to eliminate core B5");
    search.unlock = search.step+32;
    while (search.step < search.unlock && s.energy()) {
        search.advance(s);
        check(t.blue(s) && !s.b5,"Grace period violated");
        s.audit();
    }
    cout << "PASS Stage 1 and grace B5_core=0 steps=" << search.step << endl;

    fs::path dir = "tri_selftest";
    c.out = dir/"sat_control";
    c.seconds = 60;
    c.flips = 1;
    Graph clean = Graph::load("witness_n135_r68_cleanroom.txt");
    check(clean.n==135 && clean.verify()==pair<Count,Count>{0,0},"Unexpected local witness");
    int a = 0, b = 0;
    for (BS blue = clean.adj[0][134]; blue.any();) {
        a = blue.pop();
        BS partners = blue & clean.adj[0][a];
        if (partners.any()) { b = partners.pop(); break; }
    }
    Target forced(a,b,134);
    check(a<b && forced.blue(clean),"Missing planted pair");
    Graph damaged = clean;
    damaged.paint(forced.link[1],true);
    BS rows;
    rows.set(134); rows.set(a);
    Archive control(c);
    cout << "CONTROL local N=135 planted SAT repair" << endl;
    Result r = solve(damaged,damaged,rows,forced,control,0,rng,false);
    check(r.status=="SAT_E0" && r.phases==267 && r.eager>0,"SAT control failed: "+r.status);
    Graph repaired = Graph::load(c.out/"FOUND_N135_E0.txt");
    check(repaired.key==clean.key && repaired.verify()==pair<Count,Count>{0,0},"Invalid SAT repair");
    cout << "PASS forced pair Hamming=1 phases=" << r.phases << " eager=" << r.eager << endl;

    c.out = dir/"sat_lazy";
    c.flips = 0;
    Graph tiny;
    tiny.n = 8;
    for (int e = 0; e < edges(8); ++e) tiny.paint(e,false);
    rows = {};
    for (int u : {5,6,7}) rows.set(u);
    Archive lazy(c);
    r = solve(tiny,tiny,rows,Target{},lazy,0,rng,false);
    check(r.status=="UNSAT" && r.cuts==1 && r.rounds==1,"Lazy B8 cut failed");
    cout << "PASS lazy B8 cut under zero flip budget" << endl;

    c.out = dir/"sat_ext";
    Target pair135(103,115,135);
    Graph ext = extend(clean,pair135,rng);
    rows = {};
    rows.set(135);
    Archive smoke(c);
    sat_ext(ext,pair135,rows,smoke,0,rng);
    check(smoke.best < INF && smoke.stop,"Bounded sat-ext did not finish");
    Graph saved = Graph::load(c.out/("best_N136_E"+to_string(smoke.best)+".txt"));
    auto [nr,nb] = saved.verify();
    check(saved.n==136 && saved.key==ext.key && pair135.blue(saved) && nr+nb==smoke.best,
          "sat-ext checkpoint mismatch");
    cout << "PASS sat-ext N=136 R6=" << nr << " B8=" << nb << "\nALL SELF-TESTS PASS" << endl;
}

int main(int argc, char** argv) {
    try {
        Config c = parse(argc,argv);
        if (c.test) self_test();
        else run(c);
    } catch (const exception& e) {
        cerr << "ERROR " << e.what() << endl;
        return 1;
    }
}
