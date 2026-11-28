#!/usr/bin/env python3
"""One-command verification for ramsey-n134-ext-unsat:
1. Dual-verifier self-tests (ramsey_v1.py and blind ramsey_v2.py).
2. Dual-verifier checks on Cremer's 134v graph, recovered 134v control, and planted-K6 tamper control.
3. Independent C++ vs Python canonical clause-multiset SHA-256 check on BOTH n133_control.cnf (291,611 clauses)
   and n134_ext.cnf (312,826 clauses).
4. HOL4/CakeML cake_lpr LRAT proof replay:
   - Positive check: (n134_ext.cnf, n134_ext.lrat) -> s VERIFIED UNSAT
   - Negative check A: (n133_control.cnf, n134_ext.lrat) -> rejected
   - Negative check B: 1-byte corrupted LRAT -> rejected
5. Optional independent second-solver cross-solve (--kissat):
   - n134_ext.cnf -> UNSAT (rc=20)
   - n133_control.cnf -> SAT (rc=10), decoded model appended to Cremer[:133] and verified valid under V1 and blind V2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

BASE = pathlib.Path(__file__).resolve().parent
V1 = BASE / "verifiers" / "ramsey_v1.py"
V2 = BASE / "verifiers" / "ramsey_v2.py"
CREMER_SHA256 = "8ef378ad4d66478c33939e438d3a64572ec2cf7d1647ae29d3568817fedfc982"
CTRL_CNF_SHA256 = "5b27b00983d68f671e49803fd4919fcb538bace6ecb522a909fac8b879ea201e"
EXT_CNF_SHA256 = "3bfc4b7ceacf06a58b3a86789abf7bc0fc019524f43a286de8d6c3febb9c4fe7"
EXT_LRAT_SHA256 = "65d614252a72401518a60f5210c4780b45d04bf6e94fc50c10335cfd4b961636"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def run_json(cmd: list[str]) -> dict:
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return json.loads(p.stdout)


def load_graph_rows(graph_path: pathlib.Path) -> list[str]:
    rows = [ln.strip() for ln in graph_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(rows) > 1 and len(rows[0]) != len(rows[1]):
        rows = rows[1:]
    return rows


def indep_canonical_cnf_sha(graph_path: pathlib.Path, use_n: int, s: int = 6, t: int = 8) -> tuple[int, int, str]:
    rows = load_graph_rows(graph_path)
    red = [0] * use_n
    blue = [0] * use_n
    for i in range(use_n):
        for j in range(use_n):
            if i == j:
                continue
            assert rows[i][j] == rows[j][i], f"Asymmetric entry ({i},{j})"
            if rows[i][j] == "1":
                red[i] |= 1 << j
            elif rows[i][j] == "0":
                blue[i] |= 1 << j
            else:
                raise ValueError(f"Invalid entry {rows[i][j]!r}")
    clauses: list[tuple[int, ...]] = []

    def enum_k(adj: list[int], k: int, sign: int) -> None:
        def rec(depth: int, mask: int, chosen: list[int]) -> None:
            if depth == k:
                clauses.append(tuple(sorted(sign * (v + 1) for v in chosen)))
                return
            if mask.bit_count() < k - depth:
                return
            rem = mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                rec(depth + 1, rem & adj[v], chosen + [v])

        rec(0, (1 << use_n) - 1, [])

    enum_k(red, s - 1, -1)
    n_red = len(clauses)
    enum_k(blue, t - 1, +1)
    n_blue = len(clauses) - n_red
    clauses.sort()
    h = hashlib.sha256()
    for cl in clauses:
        h.update((" ".join(map(str, cl)) + "\n").encode("ascii"))
    return n_red, n_blue, h.hexdigest()


def dimacs_canonical_sha(cnf_path: pathlib.Path) -> tuple[int, int, str]:
    clauses: list[tuple[int, ...]] = []
    n_vars = n_cl = 0
    for ln in cnf_path.read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("c"):
            continue
        if ln.startswith("p cnf"):
            _, _, v, c = ln.split()
            n_vars, n_cl = int(v), int(c)
            continue
        lits = [int(x) for x in ln.split()]
        assert lits[-1] == 0
        clauses.append(tuple(sorted(lits[:-1])))
    assert len(clauses) == n_cl
    clauses.sort()
    h = hashlib.sha256()
    for cl in clauses:
        h.update((" ".join(map(str, cl)) + "\n").encode("ascii"))
    return n_vars, n_cl, h.hexdigest()


def decode_dimacs_model(stdout: str, n_vars: int) -> list[int]:
    vals: dict[int, bool] = {}
    for ln in stdout.splitlines():
        if ln.startswith("v "):
            for tok in ln.split()[1:]:
                lit = int(tok)
                if lit != 0:
                    vals[abs(lit)] = lit > 0
    assert len(vals) >= n_vars
    return [1 if vals[i] else 0 for i in range(1, n_vars + 1)]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lrat", type=pathlib.Path, default=None, help="Path to n134_ext.lrat for cake_lpr replay")
    ap.add_argument("--cake-lpr", type=pathlib.Path, default=None, help="Path to cake_lpr binary")
    ap.add_argument("--kissat", type=pathlib.Path, default=None, help="Optional path to kissat binary for cross-solve & polarity check")
    ap.add_argument("--graph-only", action="store_true", help="Explicitly skip cake_lpr LRAT proof replay")
    args = ap.parse_args()
    if bool(args.lrat) != bool(args.cake_lpr):
        ap.error("--lrat and --cake-lpr must be provided together")
    if not args.lrat and not args.graph_only:
        ap.error("Provide --lrat and --cake-lpr for full UNSAT proof replay, or pass --graph-only explicitly")

    print("=== 1. Ramsey V1 & blind V2 self-tests ===")
    subprocess.run([sys.executable, str(V1), "--self-test"], check=True)
    subprocess.run([sys.executable, str(V2), "--self-test"], check=True)

    cremer = BASE / "controls" / "n134-gpt-6.1-sol.txt"
    assert sha256_file(cremer) == CREMER_SHA256, "Cremer graph SHA-256 mismatch"
    r1 = run_json([sys.executable, str(V1), "--verify", str(cremer), "--s", "6", "--t", "8", "--n", "134"])
    r2 = run_json([sys.executable, str(V2), "--verify", str(cremer), "--s", "6", "--t", "8", "--n", "134"])
    assert r1["valid"] is True and r2["valid"] is True and r1["red_edges"] == r2["red_edges"] == 3913
    print("  Cremer n134 graph (3,913 red edges): V1=True V2=True -> PASS")

    ctrl = BASE / "controls" / "n133_control_recovered.txt"
    c1 = run_json([sys.executable, str(V1), "--verify", str(ctrl), "--s", "6", "--t", "8", "--n", "134"])
    c2 = run_json([sys.executable, str(V2), "--verify", str(ctrl), "--s", "6", "--t", "8", "--n", "134"])
    assert c1["valid"] is True and c2["valid"] is True
    print("  Positive control n133->134 recovered witness: V1=True V2=True -> PASS")

    neg = BASE / "controls" / "n134_planted_k6.txt"
    p1 = subprocess.run([sys.executable, str(V1), "--verify", str(neg), "--s", "6", "--t", "8", "--n", "134"], capture_output=True, text=True)
    p2 = subprocess.run([sys.executable, str(V2), "--verify", str(neg), "--s", "6", "--t", "8", "--n", "134"], capture_output=True, text=True)
    assert json.loads(p1.stdout)["valid"] is False and json.loads(p2.stdout)["valid"] is False
    print("  Negative control planted-K6: V1=False V2=False -> PASS")

    print("=== 2. Independent C++ vs Python CNF canonical multiset check (n133 & n134) ===")
    with tempfile.TemporaryDirectory() as td:
        tdp = pathlib.Path(td)
        cpp_bin = tdp / "encode_n134_ext"
        subprocess.run(["g++", "-O3", "-std=c++17", str(BASE / "src" / "encode_n134_ext.cpp"), "-o", str(cpp_bin)], check=True)
        cpp_ctrl = tdp / "n133_control.cnf"
        cpp_ext = tdp / "n134_ext.cnf"
        subprocess.run([str(cpp_bin), str(cremer), str(cpp_ctrl), str(cpp_ext)], check=True)
        assert sha256_file(cpp_ctrl) == CTRL_CNF_SHA256, "n133_control.cnf SHA-256 mismatch"
        assert sha256_file(cpp_ext) == EXT_CNF_SHA256, "n134_ext.cnf SHA-256 mismatch"

        nr_c, nb_c, py_ctrl_sha = indep_canonical_cnf_sha(cremer, 133, 6, 8)
        nv_c, nc_c, cpp_ctrl_sha = dimacs_canonical_sha(cpp_ctrl)
        assert nv_c == 133 and nc_c == 291611 and nr_c == 57509 and nb_c == 234102 and py_ctrl_sha == cpp_ctrl_sha

        nr_e, nb_e, py_ext_sha = indep_canonical_cnf_sha(cremer, 134, 6, 8)
        nv_e, nc_e, cpp_ext_sha = dimacs_canonical_sha(cpp_ext)
        assert nv_e == 134 and nc_e == 312826 and nr_e == 57919 and nb_e == 254907 and py_ext_sha == cpp_ext_sha
        print(f"  C++ == Python canonical multisets: n133={nc_c} ({py_ctrl_sha[:16]}), n134={nc_e} ({py_ext_sha[:16]}) -> PASS")

        if args.lrat and args.cake_lpr:
            print("=== 3. cake_lpr LRAT proof replay + 2 negative controls ===")
            lrat_sha = sha256_file(args.lrat)
            assert lrat_sha == EXT_LRAT_SHA256, f"LRAT sha256 mismatch: {lrat_sha} != {EXT_LRAT_SHA256}"
            pos = subprocess.run([str(args.cake_lpr), str(cpp_ext), str(args.lrat)], capture_output=True, text=True)
            assert pos.returncode == 0 and "s VERIFIED UNSAT" in (pos.stdout + pos.stderr), pos.stdout + pos.stderr
            print(f"  cake_lpr positive ({lrat_sha[:16]}...): s VERIFIED UNSAT -> PASS")

            neg_cnf = subprocess.run([str(args.cake_lpr), str(cpp_ctrl), str(args.lrat)], capture_output=True, text=True)
            neg_out = neg_cnf.stdout + neg_cnf.stderr
            assert "s VERIFIED UNSAT" not in neg_out and ("Checking failed" in neg_out or neg_cnf.returncode != 0)
            print("  cake_lpr negative A (n133_control.cnf + n134_ext.lrat rejected) -> PASS")

            bad_lrat = tdp / "corrupted.lrat"
            raw = bytearray(args.lrat.read_bytes())
            raw[len(raw) // 2] ^= 0xFF
            bad_lrat.write_bytes(bytes(raw))
            neg_corrupt = subprocess.run([str(args.cake_lpr), str(cpp_ext), str(bad_lrat)], capture_output=True, text=True)
            assert neg_corrupt.returncode != 0 or "s VERIFIED UNSAT" not in (neg_corrupt.stdout + neg_corrupt.stderr)
            print(f"  cake_lpr negative B (corrupted LRAT rejected, rc={neg_corrupt.returncode}) -> PASS")

        if args.kissat:
            print("=== 4. Independent kissat cross-solve & decoded n133 polarity check ===")
            k_ext = subprocess.run([str(args.kissat), "--quiet", str(cpp_ext)], capture_output=True, text=True)
            k_ctrl = subprocess.run([str(args.kissat), "--quiet", str(cpp_ctrl)], capture_output=True, text=True)
            assert k_ext.returncode == 20 and "UNSATISFIABLE" in k_ext.stdout
            assert k_ctrl.returncode == 10 and "SATISFIABLE" in k_ctrl.stdout
            bits = decode_dimacs_model(k_ctrl.stdout, 133)
            base_rows = load_graph_rows(cremer)
            mat = [list(base_rows[i][:133]) + [str(bits[i])] for i in range(133)]
            mat.append([str(b) for b in bits] + ["0"])
            rec_path = tdp / "kissat_n133_decoded.txt"
            rec_path.write_text("\n".join("".join(row) for row in mat) + "\n", encoding="utf-8")
            kv1 = run_json([sys.executable, str(V1), "--verify", str(rec_path), "--s", "6", "--t", "8", "--n", "134"])
            kv2 = run_json([sys.executable, str(V2), "--verify", str(rec_path), "--s", "6", "--t", "8", "--n", "134"])
            assert kv1["valid"] is True and kv2["valid"] is True
            print("  kissat cross-solve (n134=UNSAT, n133=SAT) + decoded model polarity V1==V2 valid -> PASS")

    if args.lrat and args.cake_lpr:
        print("=== ALL RAMSEY CHECKS PASSED (INCLUDING cake_lpr UNSAT PROOF REPLAY) ===")
    else:
        print("=== GRAPH + ENCODER CHECKS PASSED (--graph-only: cake_lpr LRAT replay skipped by request) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
