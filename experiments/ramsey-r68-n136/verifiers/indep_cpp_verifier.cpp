// Standalone independent exact C++20 clique verifier for (s=6, t=8) Ramsey graphs.
// Shares zero code with r68_diffusive_pt.cpp or r68_repair135_v3_finish.cpp.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

struct BitRow {
    uint64_t w[3] = {0, 0, 0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    int ctz() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        if (w[2]) return 128 + __builtin_ctzll(w[2]);
        return -1;
    }
    void clear(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    BitRow intersect(const BitRow& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]}};
    }
};

static uint64_t count_cliques_exact(const std::vector<BitRow>& g, BitRow cand, int k) {
    if (k == 1) return static_cast<uint64_t>(cand.popcount());
    if (cand.popcount() < k) return 0;
    uint64_t total = 0;
    while (cand.popcount() >= k) {
        int u = cand.ctz();
        cand.clear(u);
        BitRow next = cand.intersect(g[u]);
        if (k == 2) {
            total += static_cast<uint64_t>(next.popcount());
        } else if (next.popcount() >= k - 1) {
            total += count_cliques_exact(g, next, k - 1);
        }
    }
    return total;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: indep_cpp_verifier <matrix_file> [expected_n]\n";
        return 2;
    }
    std::string path = argv[1];
    int expected_n = (argc >= 3) ? std::stoi(argv[2]) : -1;
    std::ifstream in(path);
    if (!in) {
        std::cerr << "FAIL: cannot open " << path << "\n";
        return 2;
    }
    std::vector<std::string> rows;
    for (std::string line; in >> line;) rows.push_back(line);
    int n = static_cast<int>(rows.size());
    if (n <= 0 || n > 192) {
        std::cerr << "FAIL: invalid n=" << n << "\n";
        return 2;
    }
    if (expected_n > 0 && n != expected_n) {
        std::cerr << "FAIL: expected n=" << expected_n << " got n=" << n << "\n";
        return 1;
    }
    std::vector<BitRow> red(n), blue(n);
    uint64_t red_edges = 0, blue_edges = 0;
    int min_deg = n, max_deg = 0;
    for (int i = 0; i < n; ++i) {
        if (static_cast<int>(rows[i].size()) != n) {
            std::cerr << "FAIL: row " << i << " width " << rows[i].size() << " != " << n << "\n";
            return 1;
        }
    }
    for (int i = 0; i < n; ++i) {
        if (rows[i][i] != '0') {
            std::cerr << "FAIL: nonzero diagonal at " << i << "\n";
            return 1;
        }
        int deg = 0;
        for (int j = 0; j < n; ++j) {
            char c = rows[i][j];
            if (c != '0' && c != '1') {
                std::cerr << "FAIL: non-binary char at (" << i << "," << j << ")\n";
                return 1;
            }
            if (c != rows[j][i]) {
                std::cerr << "FAIL: asymmetric edge (" << i << "," << j << ")\n";
                return 1;
            }
            if (i != j) {
                if (c == '1') {
                    red[i].set(j);
                    ++deg;
                    if (i < j) ++red_edges;
                } else {
                    blue[i].set(j);
                    if (i < j) ++blue_edges;
                }
            }
        }
        min_deg = std::min(min_deg, deg);
        max_deg = std::max(max_deg, deg);
    }
    BitRow all;
    for (int i = 0; i < n; ++i) all.set(i);
    uint64_t r5 = count_cliques_exact(red, all, 5);
    uint64_t r6 = count_cliques_exact(red, all, 6);
    uint64_t b7 = count_cliques_exact(blue, all, 7);
    uint64_t b8 = count_cliques_exact(blue, all, 8);
    bool valid = (r6 == 0 && b8 == 0);
    std::cout << "FILE=" << path << " n=" << n
              << " red_edges=" << red_edges << " blue_edges=" << blue_edges
              << " deg=" << min_deg << ".." << max_deg
              << " R5=" << r5 << " R6=" << r6 << " B7=" << b7 << " B8=" << b8
              << " VERDICT=" << (valid ? "PASS_VALID_R68" : "FAIL_CONFLICT_FOUND") << "\n";
    return valid ? 0 : 1;
}
