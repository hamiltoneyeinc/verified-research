// Exact 1-vertex extension CNF encoder for R(s,t) on an n-vertex graph G:
// Finds whether there exists x in {0,1}^n (edge colors from new vertex n to 0..n-1, 1=red, 0=blue)
// such that G + {n} has NO red K_s and NO blue K_t.
// Necessary & sufficient clauses:
//   - For every red K_{s-1} C in G:  OR_{v in C} (-x_v)  (cannot connect all of C red)
//   - For every blue K_{t-1} C in G: OR_{v in C} (+x_v)  (cannot connect all of C blue)
// Compile: g++ -O3 -std=c++17 -march=x86-64-v3 -o encode_n134_ext encode_n134_ext.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>

struct BS {
    uint64_t w[3] = {0, 0, 0}; // up to 192 vertices
    inline void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline int first() const {
        for (int k = 0; k < 3; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return -1;
    }
    inline int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    inline BS operator&(const BS& o) const {
        return BS{{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]}};
    }
};

struct Encoder {
    int n;
    std::vector<BS> red_adj, blue_adj;
    std::vector<std::vector<int>> clauses;
    int cur[16];

    void enum_cliques(const std::vector<BS>& adj, int target_k, int depth, BS cand, int sign) {
        if (depth == target_k) {
            std::vector<int> cl(target_k);
            for (int i = 0; i < target_k; ++i) cl[i] = sign * (cur[i] + 1);
            clauses.push_back(std::move(cl));
            return;
        }
        int need = target_k - depth;
        if (cand.count() < need) return;
        for (int v = cand.first(); v >= 0; v = cand.first()) {
            cand.reset(v);
            cur[depth] = v;
            enum_cliques(adj, target_k, depth + 1, cand & adj[v], sign);
        }
    }

    void run(const std::vector<std::string>& rows, int use_n, int s, int t, const char* out_cnf) {
        n = use_n;
        red_adj.assign(n, BS{});
        blue_adj.assign(n, BS{});
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (rows[i][j] == '1') {
                    red_adj[i].set(j);
                } else {
                    blue_adj[i].set(j);
                }
            }
        }
        clauses.clear();
        BS all{};
        for (int i = 0; i < n; ++i) all.set(i);
        enum_cliques(red_adj, s - 1, 0, all, -1);
        size_t n_red = clauses.size();
        enum_cliques(blue_adj, t - 1, 0, all, +1);
        size_t n_blue = clauses.size() - n_red;

        std::ofstream out(out_cnf);
        out << "p cnf " << n << " " << clauses.size() << "\n";
        for (const auto& cl : clauses) {
            for (int lit : cl) out << lit << " ";
            out << "0\n";
        }
        printf("Encoded %s: n=%d R(%d,%d) red_K%d=%zu blue_K%d=%zu total_clauses=%zu\n",
               out_cnf, n, s, t, s - 1, n_red, t - 1, n_blue, clauses.size());
    }
};

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: encode_n134_ext graph.txt control_out.cnf ext_out.cnf\n");
        return 1;
    }
    std::ifstream in(argv[1]);
    std::vector<std::string> rows;
    std::string line;
    while (std::getline(in, line)) {
        while (!line.empty() && (line.back() == '\r' || line.back() == '\n' || line.back() == ' ')) line.pop_back();
        if (!line.empty()) rows.push_back(line);
    }
    if (rows.size() > 1 && rows[0].size() != rows[1].size()) rows.erase(rows.begin());
    int N = (int)rows.size();
    Encoder enc;
    // Positive control: withhold last vertex (n = N-1 = 133 -> MUST BE SAT!)
    enc.run(rows, N - 1, 6, 8, argv[2]);
    // Live 1-vertex extension kill test: n = N = 134 -> SAT gives R(6,8)>=136, UNSAT proves no 1-vertex append exists!
    enc.run(rows, N, 6, 8, argv[3]);
    return 0;
}
