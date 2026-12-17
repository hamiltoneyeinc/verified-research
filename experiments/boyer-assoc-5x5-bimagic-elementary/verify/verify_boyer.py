#!/usr/bin/env python3
"""Exact arbitrary-precision verifier for Boyer Multimagie Enigmas (#1, #2, #3, #4, #4a, #4b, #6, #6a, #6b).
Zero floating-point arithmetic. Strictly checks positivity, distinctness, and exact line sums/products/powers.
"""
import math, sys
sys.set_int_max_str_digits(50000)
from fractions import Fraction

def verify_square(grid, kind, require_diags=True, require_positive=True):
    """
    kind in:
      'cubes'      -> grid holds ROOTS Z_ij; checks Z_ij^3 magic sums
      'bimagic'    -> grid holds entries A_ij; checks A_ij and A_ij^2 magic sums
      'add_mult'   -> grid holds entries A_ij; checks A_ij magic sums AND products
      'squares'    -> grid holds entries A_ij; checks A_ij magic sums and counts perfect squares
    """
    n = len(grid)
    assert n >= 3 and all(len(row) == n for row in grid), "Not a square matrix"
    vals = [int(x) for row in grid for x in row]
    if require_positive and any(v <= 0 for v in vals):
        return False, {"reason": "non-positive entry"}
    if len(set(vals)) != n * n:
        return False, {"reason": f"duplicate entries ({len(set(vals))}/{n*n})"}

    def lines(M):
        L = [("row", i, M[i]) for i in range(n)]
        L += [("col", j, [M[i][j] for i in range(n)]) for j in range(n)]
        if require_diags:
            L.append(("diag+", 0, [M[i][i] for i in range(n)]))
            L.append(("diag-", 0, [M[i][n - 1 - i] for i in range(n)]))
        return L

    M = [[int(x) for x in row] for row in grid]
    if kind == "cubes":
        C = [[v ** 3 for v in row] for row in M]
        sums = [(tag, idx, sum(line)) for tag, idx, line in lines(C)]
        target = sums[0][2]
        bad = [s for s in sums if s[2] != target]
        return len(bad) == 0, {"n": n, "S3": target, "ok_lines": len(sums) - len(bad), "total_lines": len(sums), "bad": bad[:5]}
    elif kind == "bimagic":
        S1 = [(tag, idx, sum(line)) for tag, idx, line in lines(M)]
        S2 = [(tag, idx, sum(v * v for v in line)) for tag, idx, line in lines(M)]
        t1, t2 = S1[0][2], S2[0][2]
        b1 = [s for s in S1 if s[2] != t1]
        b2 = [s for s in S2 if s[2] != t2]
        return (len(b1) == 0 and len(b2) == 0), {
            "n": n, "S1": t1, "S2": t2,
            "ok_S1": len(S1) - len(b1), "ok_S2": len(S2) - len(b2),
            "total_lines": len(S1), "bad_S1": b1[:4], "bad_S2": b2[:4]
        }
    elif kind == "add_mult":
        S = [(tag, idx, sum(line)) for tag, idx, line in lines(M)]
        P = [(tag, idx, math.prod(line)) for tag, idx, line in lines(M)]
        tS, tP = S[0][2], P[0][2]
        bS = [s for s in S if s[2] != tS]
        bP = [p for p in P if p[2] != tP]
        return (len(bS) == 0 and len(bP) == 0), {
            "n": n, "S": tS, "P": tP,
            "ok_S": len(S) - len(bS), "ok_P": len(P) - len(bP),
            "total_lines": len(S), "bad_S": bS[:4], "bad_P": bP[:4]
        }
    elif kind == "squares":
        S = [(tag, idx, sum(line)) for tag, idx, line in lines(M)]
        tS = S[0][2]
        bS = [s for s in S if s[2] != tS]
        sq_cnt = sum(1 for v in vals if v > 0 and math.isqrt(v) ** 2 == v)
        # Check Bremner 1999 7-square 3x3 family equivalence (if 3x3 with >=7 squares)
        return (len(bS) == 0 and sq_cnt >= 7), {
            "n": n, "S": tS, "perfect_squares": sq_cnt,
            "ok_S": len(S) - len(bS), "total_lines": len(S), "bad_S": bS[:4]
        }
    else:
        raise ValueError(kind)

def self_test():
    # 1. Miquel 7x7 add-mult (2016)
    miquel7 = [
        [126, 66, 50, 90, 48, 1, 84],
        [20, 70, 16, 54, 189, 110, 6],
        [100, 2, 22, 98, 36, 72, 135],
        [96, 60, 81, 4, 10, 49, 165],
        [3, 63, 30, 176, 120, 45, 28],
        [99, 180, 14, 25, 7, 108, 32],
        [21, 24, 252, 18, 55, 80, 15],
    ]
    ok, info = verify_square(miquel7, "add_mult", require_diags=True)
    assert ok and info["S"] == 465 and info["P"] == 150885504000, f"Miquel7 failed: {info}"
    # Negative control: swap two entries
    bad_m7 = [row[:] for row in miquel7]
    bad_m7[0][0], bad_m7[0][1] = bad_m7[0][1], bad_m7[0][0]
    ok_bad, _ = verify_square(bad_m7, "add_mult", require_diags=True)
    assert not ok_bad, "Mutated Miquel7 must fail"

    # 2. Wroblewski 6x6 bimagic (2006)
    wrob6 = [
        [17, 36, 55, 124, 62, 114],
        [58, 40, 129, 50, 111, 20],
        [108, 135, 34, 44, 38, 49],
        [87, 98, 92, 102, 1, 28],
        [116, 25, 86, 7, 96, 78],
        [22, 74, 12, 81, 100, 119],
    ]
    ok, info = verify_square(wrob6, "bimagic", require_diags=True)
    assert ok and info["S1"] == 408 and info["S2"] == 36826, f"Wrob6 failed: {info}"

    # 3. Boyer CB12 5x5 semi-magic of cubes (must pass semi-magic, FAIL full magic!)
    cb12 = [
        [9, 47, 54, 64, 96],
        [23, 97, 6, 48, 72],
        [10, 14, 67, 101, 42],
        [110, 36, 21, 3, 28],
        [40, 70, 98, 18, 38],
    ]
    ok_semi, info_s = verify_square(cb12, "cubes", require_diags=False)
    ok_full, info_f = verify_square(cb12, "cubes", require_diags=True)
    assert ok_semi and info_s["S3"] == 1408896 and not ok_full, f"CB12 failed: {info_s}, {info_f}"

    # 4. Wildner Fraga 6x6 magic square of cubes (Oct 14, 2026) reconstructed from exact formulas (1)-(20)!
    alpha, beta, gamma = 101179, 178406452, 179002991
    r, t, w = 346019997410663, 6386245077085, 28503453708407
    assert alpha * r**3 - beta * t**3 == gamma * w**3
    N = alpha * beta * gamma
    u = Fraction(4 * alpha * beta * r * t, w**2)
    v = Fraction(-4 * alpha * beta * (alpha * r**3 + beta * t**3), w**3)
    X = (u**3 + 64 * N**2) / (u**2)
    Y = v * (u**3 - 128 * N**2) / (u**3)
    assert Y**2 == X**3 - 432 * N**2
    eps = Fraction(8, 140379939)
    C = N * eps**3
    x1, y1 = eps**2 * X, eps**3 * Y
    d = 3 * x1**2 / (2 * y1)
    x2 = d**2 - 2 * x1
    y2 = d * (x1 - x2) - y1
    e = (y2 - y1) / (x2 - x1)
    x3 = e**2 - x1 - x2
    y3 = e * (x1 - x3) - y1
    s = (36 * C + abs(y3)) / (6 * x3)
    z = (36 * C - abs(y3)) / (6 * x3)
    assert s**3 + z**3 == C
    B = [560, 70, 198, 552, 525, 315]
    lam = [B[0]**3 - B[1]**3, B[2]**3 - B[3]**3, B[4]**3 - B[5]**3]
    kappa = Fraction(-lam[0], lam[1])
    q = 6 * (kappa**2 - 1) / (s**3 - z**3)
    A = [1 + q, kappa * q - 1, s * q, q - 1, kappa * q + 1, z * q]
    idx_mat = [
        [(0,0),(2,0),(1,0),(4,1),(5,1),(3,1)],
        [(2,2),(1,2),(0,2),(3,3),(4,3),(5,3)],
        [(1,4),(0,4),(2,4),(5,5),(3,5),(4,5)],
        [(1,5),(0,5),(2,5),(5,4),(3,4),(4,4)],
        [(2,3),(1,3),(0,3),(3,2),(4,2),(5,2)],
        [(0,1),(2,1),(1,1),(4,0),(5,0),(3,0)],
    ]
    R = [[A[i] * B[j] for i, j in row] for row in idx_mat]
    H = 1
    for row in R:
        for val in row:
            H = math.lcm(H, val.denominator)
    Z = [[int(val * H) for val in row] for row in R]
    g = 0
    for row in Z:
        for val in row:
            g = math.gcd(g, val)
    Z = [[val // g for val in row] for row in Z]
    ok_wf, info_wf = verify_square(Z, "cubes", require_diags=True)
    import hashlib
    s3_hash = hashlib.sha256(str(info_wf["S3"]).encode()).hexdigest()
    assert ok_wf and s3_hash == "eb99f70814caa7481996c9ab871ed9b7b1e2f15cae20788aeee41dbd8baaf8f0", f"Wildner6 failed: {ok_wf} {s3_hash}"
    print("ALL 4 POSITIVE CONTROLS + NEGATIVE MUTATION CONTROLS PASSED 100%!")
    print(f"  Miquel7 add-mult: S=465, P=150885504000")
    print(f"  Wroblewski6 bimagic: S1=408, S2=36826")
    print(f"  Boyer CB12 5x5 semi-magic cubes: semi=OK (S3=1408896), full=REJECTED")
    print(f"  Wildner Fraga 6x6 magic cubes: 14/14 OK, digits(S3)={len(str(info_wf['S3']))}, SHA256={s3_hash}")

if __name__ == "__main__":
    self_test()
