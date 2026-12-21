#!/usr/bin/env python3
"""Zero-dependency Python 3 verifier for the explicit Ramsey graph witnesses:
  1. R(3, 20) >= 113: three pairwise non-isomorphic 112-vertex triangle-free graphs
     (3-20-112-1.g6, 3-20-112-2.g6, 3-20-112-3.g6) with exact alpha(G) = 19.
  2. R(B_3, B_15) >= 34: 33-vertex book-Ramsey lower-bound graph
     (book-ramsey-3-15-lower-34.g6, due to laserbear 2026) with max red common neighbors <= 2
     and max blue common neighbors <= 14.

Includes SHA-256 checks, elementary structural distinction checks (degree histograms and C4
common-neighbor pair sums), and built-in single-edge mutant negative controls.
"""
import argparse
import hashlib
import json
import sys
import time
from collections import Counter
from pathlib import Path

EXPECTED_SHA256 = {
    "3-20-112-1.g6": "f6c0c502f0088113e79bf41ffda206f2a81b8b4399f307f05a5e7165a967bea4",
    "3-20-112-2.g6": "f815bc2de2290c96b31dc73078b26c7c425eaf22da612d4b21168768fa7800f9",
    "3-20-112-3.g6": "71a203c7119e07300223a658502dd5fb885621cca919556d30d195efa08c20e9",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode_g6(path: Path):
    s = path.read_text().strip()
    if s.startswith(">>graph6<<"):
        s = s[len(">>graph6<<"):]
    bs = [ord(c) - 63 for c in s]
    if bs[0] == 63:
        n = (bs[1] << 12) | (bs[2] << 6) | bs[3]
        idx = 4
    else:
        n = bs[0]
        idx = 1
    bits = []
    for b in bs[idx:]:
        for sh in range(5, -1, -1):
            bits.append((b >> sh) & 1)
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return n, adj


def count_edges_triangles_c4(n, adj):
    edges = sum(m.bit_count() for m in adj) // 2
    tri3 = 0
    c4_sum = 0
    for i in range(n):
        ai = adj[i]
        for j in range(i + 1, n):
            cn = (ai & adj[j]).bit_count()
            if (ai >> j) & 1:
                tri3 += cn
            c4_sum += cn * (cn - 1) // 2
    if tri3 % 3 != 0:
        raise RuntimeError("Triangle count not divisible by 3")
    deg_hist = dict(sorted(Counter(m.bit_count() for m in adj).items()))
    return edges, tri3 // 3, c4_sum, deg_hist


def exact_alpha_bb(n, adj):
    """Exact maximum independent set via greedy-coloring branch-and-bound on the complement."""
    full_mask = (1 << n) - 1
    comp = [(full_mask ^ adj[i]) & ~(1 << i) for i in range(n)]
    best = [0]
    best_set = [0]

    # Seed lower bound with greedy minimum-degree independent set
    rem = full_mask
    gmask = 0
    while rem:
        best_v, best_d = -1, n + 1
        tmp = rem
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (adj[v] & rem).bit_count()
            if d < best_d:
                best_d, best_v = d, v
            tmp ^= lsb
        gmask |= 1 << best_v
        rem &= ~((1 << best_v) | adj[best_v])
    best[0] = gmask.bit_count()
    best_set[0] = gmask

    def color_order(cand):
        order, cols = [], []
        r = cand
        c = 0
        while r:
            c += 1
            avail = r
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                r ^= lsb
                avail ^= lsb
                order.append(v)
                cols.append(c)
                avail &= ~comp[v]
        return order, cols

    def search(cand, cur_size, cur_mask):
        if not cand:
            if cur_size > best[0]:
                best[0] = cur_size
                best_set[0] = cur_mask
            return
        if cur_size + cand.bit_count() <= best[0]:
            return
        order, cols = color_order(cand)
        sub = cand
        for idx in range(len(order) - 1, -1, -1):
            if cur_size + cols[idx] <= best[0]:
                return
            v = order[idx]
            bit = 1 << v
            sub ^= bit
            search(sub & comp[v], cur_size + 1, cur_mask | bit)

    search(full_mask, 0, 0)
    wit = [i for i in range(n) if (best_set[0] >> i) & 1]
    for a in range(len(wit)):
        for b in range(a + 1, len(wit)):
            if (adj[wit[a]] >> wit[b]) & 1:
                raise RuntimeError("Returned witness is not an independent set")
    return best[0], wit


def verify_book_free(n, adj, max_r, max_b):
    full_mask = (1 << n) - 1
    red_max = 0
    blue_max = 0
    for i in range(n):
        ai = adj[i]
        bi = (full_mask ^ ai) & ~(1 << i)
        for j in range(i + 1, n):
            if (ai >> j) & 1:
                cn = (ai & adj[j]).bit_count()
                if cn > red_max:
                    red_max = cn
            else:
                bj = (full_mask ^ adj[j]) & ~(1 << j)
                cn = (bi & bj).bit_count()
                if cn > blue_max:
                    blue_max = cn
    return red_max <= max_r and blue_max <= max_b, red_max, blue_max


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify explicit Ramsey witnesses (zero dependencies)")
    ap.add_argument("--dir", type=Path, default=Path(__file__).resolve().parent / "witnesses")
    ap.add_argument("--skip-alpha", action="store_true", help="Check structure/K3/book only (skip exact alpha=19)")
    args = ap.parse_args()

    wdir = args.dir
    t0 = time.monotonic()
    report = {"witness_dir": str(wdir), "r320_witnesses": [], "b315_lower33": None, "controls": {}}

    # 1. Verify three R(3, 20) >= 113 witnesses
    signatures = set()
    for fname, exp_sha in EXPECTED_SHA256.items():
        p = wdir / fname
        sha = sha256_file(p)
        if sha != exp_sha:
            raise RuntimeError(f"SHA-256 mismatch on {p}: {sha} != {exp_sha}")
        n, adj = decode_g6(p)
        edges, k3, c4_sum, deg_hist = count_edges_triangles_c4(n, adj)
        if n != 112 or k3 != 0:
            raise RuntimeError(f"Invalid (3, 20) witness {fname}: n={n}, k3={k3}")
        alpha = None
        if not args.skip_alpha:
            alpha, _ = exact_alpha_bb(n, adj)
            if alpha != 19:
                raise RuntimeError(f"Expected alpha=19 on {fname}, got {alpha}")
        sig = (edges, tuple(sorted(deg_hist.items())), c4_sum)
        signatures.add(sig)
        report["r320_witnesses"].append({
            "file": fname,
            "sha256": sha,
            "n": n,
            "edges": edges,
            "k3": k3,
            "alpha_exact": alpha,
            "c4_pair_sum": c4_sum,
            "deg_hist": deg_hist,
        })

    if len(signatures) != 3:
        raise RuntimeError("Three R(3, 20) witnesses did not have distinct elementary invariants")
    report["r320_pairwise_distinct_elementary"] = True

    # Negative control: adding an edge between two neighbors of vertex 0 must create a triangle
    n0, adj0 = decode_g6(wdir / "3-20-112-1.g6")
    nbrs0 = [j for j in range(n0) if (adj0[0] >> j) & 1]
    adj_mut = list(adj0)
    u, v = nbrs0[0], nbrs0[1]
    adj_mut[u] |= 1 << v
    adj_mut[v] |= 1 << u
    _, k3_mut, _, _ = count_edges_triangles_c4(n0, adj_mut)
    if k3_mut <= 0:
        raise RuntimeError("Mutant negative control failed to trigger triangle detection")
    report["controls"]["r320_triangle_mutant_caught"] = True

    # 2. Verify 33-vertex R(B_3, B_15) >= 34 lower-bound witness (laserbear 2026)
    p33 = wdir / "book-ramsey-3-15-lower-34.g6"
    n33, adj33 = decode_g6(p33)
    edges33, _, _, deg33 = count_edges_triangles_c4(n33, adj33)
    ok33, rmax, bmax = verify_book_free(n33, adj33, 2, 14)
    if n33 != 33 or edges33 != 194 or not ok33:
        raise RuntimeError(f"Invalid R(B3, B15) >= 34 witness: n={n33}, e={edges33}, r={rmax}, b={bmax}")
    report["b315_lower33"] = {
        "file": p33.name,
        "sha256": sha256_file(p33),
        "n": n33,
        "edges": edges33,
        "deg_hist": deg33,
        "max_red_cn": rmax,
        "max_blue_cn": bmax,
        "book_free_b3_b15": ok33,
    }

    report["total_wall_s"] = round(time.monotonic() - t0, 3)
    report["status"] = "ALL_WITNESSES_VERIFIED"
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
