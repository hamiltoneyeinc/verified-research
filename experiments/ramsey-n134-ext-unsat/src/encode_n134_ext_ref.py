#!/usr/bin/env python3
"""Independent Python 1-vertex Ramsey extension CNF encoder for clause-set cross-checking against C++."""
from __future__ import annotations

import pathlib
import sys


def load_adj(path: pathlib.Path) -> list[str]:
    rows = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(rows) > 1 and len(rows[0]) != len(rows[1]):
        rows = rows[1:]
    n = len(rows)
    assert all(len(r) == n for r in rows), "matrix must be square"
    return rows


def enum_cliques_clauses(rows: list[str], use_n: int, s: int, t: int) -> tuple[list[tuple[int, ...]], int, int]:
    red_adj = [0] * use_n
    blue_adj = [0] * use_n
    for i in range(use_n):
        ri = rows[i]
        for j in range(i + 1, use_n):
            if ri[j] == "1":
                red_adj[i] |= 1 << j
            else:
                blue_adj[i] |= 1 << j

    clauses: list[tuple[int, ...]] = []

    def rec(adj: list[int], need: int, cand: int, cur: list[int], sign: int) -> None:
        if need == 0:
            clauses.append(tuple(sign * (v + 1) for v in cur))
            return
        if cand.bit_count() < need:
            return
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            cur.append(v)
            rec(adj, need - 1, cand & adj[v], cur, sign)
            cur.pop()

    all_mask = (1 << use_n) - 1
    rec(red_adj, s - 1, all_mask, [], -1)
    n_red = len(clauses)
    rec(blue_adj, t - 1, all_mask, [], +1)
    n_blue = len(clauses) - n_red
    return clauses, n_red, n_blue


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: encode_n134_ext_ref.py graph.txt out_ext.cnf", file=sys.stderr)
        return 1
    rows = load_adj(pathlib.Path(sys.argv[1]))
    clauses, n_red, n_blue = enum_cliques_clauses(rows, len(rows), 6, 8)
    with open(sys.argv[2], "w", encoding="utf-8") as out:
        out.write(f"p cnf {len(rows)} {len(clauses)}\n")
        for cl in clauses:
            out.write(" ".join(map(str, cl)) + " 0\n")
    print(f"Python ref encoded: n={len(rows)} red_K5={n_red} blue_K7={n_blue} total={len(clauses)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
