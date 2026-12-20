#!/usr/bin/env python3
"""Standalone zero-dependency verifier for the explicit classical Ramsey witnesses.

Verifies from graph6 (.g6) files alone:
  1. witness_r67_n115.g6  (115 vertices): K_6-free red, K_7-free blue => R(6, 7) >= 116
  2. witness_r68_n137.g6  (137 vertices): K_6-free red, K_8-free blue => R(6, 8) >= 138
  3. witness_r811_n460.g6 (460 vertices): exact 4-copy Theorem 9 complement blowup of
     witness_r67_n115.g6, Goodman triangle identity, and exhaustive red K_8 = 0
     (=> blue K_11 = 0 by Xu-Xie-Exoo-Radziszowski 2004 Theorem 9, hence R(8, 11) >= 461).

Also runs fixed, preselected non-neutral single-edge-flip negative controls (counting
every attempted mutation unconditionally and failing on any missed detection).

Usage:
  python3 verify_all_witnesses.py [--dir .] [--skip-negative-controls]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

EXPECTED_SHA256 = {
    "witness_r67_n115.g6": "7c01d02bc20ebdba2bd0d573e0f4663523fc77b921435cacfe1321dce9b9cd19",
    "witness_r68_n137.g6": "e4524f73152a74856c2ff429d36c5e28be2cc6ea506e5c214ca32d4d9a3b0993",
    "witness_r811_n460.g6": "1e1b139266e0e96153140e89d47dbb63c9211ef3d87b90d273373e3b63362cae",
}

# Fixed preselected non-neutral pairs (u, v, target_color):
# flipping (u, v) to target_color ('R' or 'B') is guaranteed to create at least one forbidden clique.
FIXED_CONTROLS = {
    "witness_r67_n115.g6": [
        (0, 1, "R"), (0, 2, "R"), (0, 4, "R"), (0, 5, "R"), (0, 6, "R"),
        (0, 3, "B"), (0, 7, "B"), (0, 8, "B"), (0, 10, "B"), (0, 11, "B"),
    ],
    "witness_r68_n137.g6": [
        (0, 1, "R"), (0, 4, "R"), (0, 5, "R"), (0, 6, "R"), (0, 9, "R"),
        (0, 2, "B"), (0, 3, "B"), (0, 7, "B"), (0, 8, "B"), (0, 10, "B"),
    ],
    "witness_r811_n460.g6": [
        (0, 3, "R"), (0, 7, "R"), (0, 8, "R"), (0, 10, "R"), (0, 11, "R"),
    ],
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_graph6(raw: bytes) -> list[int]:
    """Decode an undirected graph6 string into bitmask adjacency lists."""
    s = raw.strip()
    if s.startswith(b">>graph6<<"):
        s = s[10:]
    if not s:
        raise ValueError("Empty graph6 input")
    b0 = s[0] - 63
    if b0 <= 62:
        n = b0
        idx = 1
    elif b0 == 63:
        if len(s) < 4:
            raise ValueError("Truncated extended graph6 header")
        if s[1] - 63 == 63:
            raise ValueError("Graphs with n >= 258048 not supported")
        n = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63)
        idx = 4
    else:
        raise ValueError(f"Invalid graph6 header byte: {s[0]}")

    needed_bits = n * (n - 1) // 2
    payload = s[idx:]
    bits: list[int] = []
    for ch in payload:
        val = ch - 63
        if val < 0 or val > 63:
            raise ValueError(f"Invalid graph6 payload byte: {ch}")
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((val >> shift) & 1)
    if len(bits) < needed_bits or len(bits) >= needed_bits + 6:
        raise ValueError(f"Invalid graph6 payload length: {len(bits)} bits for n={n}")
    if any(bits[needed_bits:]):
        raise ValueError("Non-zero padding bits in graph6 payload")

    adj = [0] * n
    pos = 0
    for j in range(1, n):
        bit_j = 1 << j
        for i in range(j):
            if bits[pos]:
                adj[i] |= bit_j
                adj[j] |= 1 << i
            pos += 1
    return adj


def complement_adj(adj: list[int]) -> list[int]:
    n = len(adj)
    full = (1 << n) - 1
    return [(full ^ adj[v] ^ (1 << v)) for v in range(n)]


def count_cliques_exact(adj: list[int], k: int, stop_at_one: bool = False) -> int:
    """Exact bitmask clique counter for order k."""
    n = len(adj)
    if k == 1:
        return n
    if k == 2:
        return sum(m.bit_count() for m in adj) // 2
    fwd = [adj[u] & ~((1 << (u + 1)) - 1) for u in range(n)]
    if k == 3:
        total = 0
        for u in range(n):
            c = fwd[u]
            while c:
                lsb = c & -c
                v = lsb.bit_length() - 1
                c ^= lsb
                total += (c & fwd[v]).bit_count()
        return total

    def recurse(cand: int, depth: int) -> int:
        if depth == 1:
            return cand.bit_count()
        if depth == 2:
            acc = 0
            c = cand
            while c:
                lsb = c & -c
                v = lsb.bit_length() - 1
                c ^= lsb
                acc += (c & fwd[v]).bit_count()
                if stop_at_one and acc:
                    return acc
            return acc
        acc = 0
        c = cand
        while c.bit_count() >= depth:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            nxt = c & fwd[v]
            if nxt.bit_count() >= depth - 1:
                acc += recurse(nxt, depth - 1)
                if stop_at_one and acc:
                    return acc
        return acc

    total = 0
    for u in range(n - k + 1):
        nu = fwd[u]
        if nu.bit_count() >= k - 1:
            total += recurse(nu, k - 1)
            if stop_at_one and total:
                return total
    return total


def goodman_check(red: list[int], blue: list[int]) -> dict:
    n = len(red)
    r3 = count_cliques_exact(red, 3)
    b3 = count_cliques_exact(blue, 3)
    lhs = r3 + b3
    rhs = (n * (n - 1) * (n - 2) // 6) - sum(red[v].bit_count() * blue[v].bit_count() for v in range(n)) // 2
    return {"red_K3": r3, "blue_K3": b3, "lhs": lhs, "rhs": rhs, "ok": lhs == rhs}


def verify_classical_witness(path: Path, expected_n: int, s: int, t: int, run_controls: bool) -> dict:
    t0 = time.monotonic()
    digest = sha256_file(path)
    expected_digest = EXPECTED_SHA256[path.name]
    if digest != expected_digest:
        raise AssertionError(f"SHA-256 mismatch on {path.name}: {digest} != {expected_digest}")
    red = parse_graph6(path.read_bytes())
    n = len(red)
    if n != expected_n:
        raise AssertionError(f"Order mismatch on {path.name}: {n} != {expected_n}")
    blue = complement_adj(red)
    r_degs = [m.bit_count() for m in red]
    b_degs = [m.bit_count() for m in blue]
    red_ks = count_cliques_exact(red, s)
    blue_kt = count_cliques_exact(blue, t)
    goodman = goodman_check(red, blue)

    controls = {"tested": 0, "detected": 0}
    if run_controls:
        for u, v, target in FIXED_CONTROLS[path.name]:
            is_red = bool((red[u] >> v) & 1)
            if target == "R":
                if is_red:
                    raise AssertionError(f"Preselected red-flip pair ({u},{v}) is already red in {path.name}")
                red[u] |= 1 << v
                red[v] |= 1 << u
                found = count_cliques_exact(red, s, stop_at_one=True)
                red[u] ^= 1 << v
                red[v] ^= 1 << u
            elif target == "B":
                if not is_red:
                    raise AssertionError(f"Preselected blue-flip pair ({u},{v}) is already blue in {path.name}")
                blue[u] |= 1 << v
                blue[v] |= 1 << u
                found = count_cliques_exact(blue, t, stop_at_one=True)
                blue[u] ^= 1 << v
                blue[v] ^= 1 << u
            else:
                raise AssertionError(f"Unknown control target {target}")
            controls["tested"] += 1
            if found > 0:
                controls["detected"] += 1
            else:
                raise AssertionError(f"Missed negative control ({u},{v}->{target}) on {path.name}")

    if red_ks != 0 or blue_kt != 0 or not goodman["ok"]:
        raise AssertionError(f"Witness verification failed on {path.name}: red_K{s}={red_ks}, blue_K{t}={blue_kt}")
    return {
        "file": path.name,
        "sha256": digest,
        "n": n,
        "red_edges": sum(r_degs) // 2,
        "blue_edges": sum(b_degs) // 2,
        "red_deg_range": [min(r_degs), max(r_degs)],
        "blue_deg_range": [min(b_degs), max(b_degs)],
        f"red_K{s}": red_ks,
        f"blue_K{t}": blue_kt,
        "goodman": goodman,
        "negative_controls": controls,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "status": "PASS",
    }


def verify_theorem9_460(path_460: Path, path_115: Path, run_controls: bool) -> dict:
    t0 = time.monotonic()
    digest = sha256_file(path_460)
    if digest != EXPECTED_SHA256[path_460.name]:
        raise AssertionError(f"SHA-256 mismatch on {path_460.name}: {digest}")
    red_460 = parse_graph6(path_460.read_bytes())
    red_115 = parse_graph6(path_115.read_bytes())
    if len(red_460) != 460 or len(red_115) != 115:
        raise AssertionError("Unexpected vertex count in Theorem 9 verification")

    m = 115
    for c1 in range(4):
        for c2 in range(c1, 4):
            diff = (c1 - c2) % 4
            for u in range(m):
                i = c1 * m + u
                start_v = u + 1 if c1 == c2 else 0
                for v in range(start_v, m):
                    j = c2 * m + v
                    g_uv = (red_115[u] >> v) & 1
                    if diff == 0:
                        h_edge = g_uv
                    elif diff in (1, 3):
                        h_edge = 1 if (u == v or g_uv == 1) else 0
                    else:
                        h_edge = 1 if (u != v) else 0
                    expected_red = 1 - h_edge
                    actual_red = (red_460[i] >> j) & 1
                    if actual_red != expected_red:
                        raise AssertionError(f"Theorem 9 mismatch at ({c1},{u})-({c2},{v}): {actual_red} != {expected_red}")

    blue_460 = complement_adj(red_460)
    r_degs = [mask.bit_count() for mask in red_460]
    b_degs = [mask.bit_count() for mask in blue_460]
    goodman = goodman_check(red_460, blue_460)
    red_k8 = count_cliques_exact(red_460, 8)
    if red_k8 != 0 or not goodman["ok"]:
        raise AssertionError(f"G_460 failed checks: red_K8={red_k8}, goodman={goodman}")

    controls = {"tested": 0, "detected": 0}
    if run_controls:
        for u, v, target in FIXED_CONTROLS[path_460.name]:
            assert target == "R"
            if (red_460[u] >> v) & 1:
                raise AssertionError(f"Preselected red-flip pair ({u},{v}) is already red in {path_460.name}")
            red_460[u] |= 1 << v
            red_460[v] |= 1 << u
            found = count_cliques_exact(red_460, 8, stop_at_one=True)
            red_460[u] ^= 1 << v
            red_460[v] ^= 1 << u
            controls["tested"] += 1
            if found > 0:
                controls["detected"] += 1
            else:
                raise AssertionError(f"Missed red-K8 negative control ({u},{v}) on {path_460.name}")

    return {
        "file": path_460.name,
        "sha256": digest,
        "n": 460,
        "exact_4copy_theorem9_complement_match": True,
        "red_edges": sum(r_degs) // 2,
        "blue_edges": sum(b_degs) // 2,
        "red_deg_range": [min(r_degs), max(r_degs)],
        "blue_deg_range": [min(b_degs), max(b_degs)],
        "red_K8": red_k8,
        "blue_K11_proved_by_theorem9_projection": True,
        "goodman": goodman,
        "negative_red_K8_controls": controls,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "status": "PASS",
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify explicit classical Ramsey graph6 witnesses.")
    ap.add_argument("--dir", type=Path, default=Path(__file__).resolve().parent, help="Directory holding .g6 files")
    ap.add_argument("--skip-negative-controls", action="store_true", help="Skip single-edge-flip negative controls")
    args = ap.parse_args()
    run_controls = not args.skip_negative_controls

    results = {
        "R(6,7)>=116": verify_classical_witness(args.dir / "witness_r67_n115.g6", 115, 6, 7, run_controls),
        "R(6,8)>=138": verify_classical_witness(args.dir / "witness_r68_n137.g6", 137, 6, 8, run_controls),
        "R(8,11)>=461": verify_theorem9_460(args.dir / "witness_r811_n460.g6", args.dir / "witness_r67_n115.g6", run_controls),
    }
    print(json.dumps({"overall_status": "PASS", "results": results}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
