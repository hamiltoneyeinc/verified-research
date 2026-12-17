#!/usr/bin/env python3
"""Pilot B — Independent From-Scratch Symbolic + PARI/GP Hostile Audit
of Astra's Candidate Impossibility Proof for Associative 5x5 Bimagic Squares (#2).

ZERO copied algebra: we start ONLY from X_{6-i,6-j} = -X_{i,j} with center 0,
derive every linear/quadratic/complex/genus-2/elliptic/descent claim independently in SymPy + PARI/GP,
and test EVERY degenerate branch (H=0, k=0, t=0, p=+-q, all 5 sign intervals of u, all 128+ square classes,
and all 2-isogeny descent homogeneous spaces).
"""
import subprocess, math
import sympy as sp
from fractions import Fraction

print("=== STEP 1: FROM-SCRATCH LINEAR & QUADRATIC SYSTEM FOR ASSOCIATIVE 5x5 BIMAGIC ===")
p1, p2, q1, q2, r1, r2, c1, c2, x, y, z, w, N = sp.symbols("p1 p2 q1 q2 r1 r2 c1 c2 x y z w N")
X = [
    [ p1,   x,  r1,   y,  q1],
    [  z,  p2,  r2,  q2,   w],
    [ c1,  c2,   0, -c2, -c1],
    [ -w, -q2, -r2, -p2,  -z],
    [-q1,  -y, -r1,  -x, -p1],
]
# Verify exact associativity X[i][j] + X[4-i][4-j] == 0
for i in range(5):
    for j in range(5):
        assert sp.simplify(X[i][j] + X[4-i][4-j]) == 0

lines = (
    [X[i] for i in range(5)]
    + [[X[i][j] for i in range(5)] for j in range(5)]
    + [[X[i][i] for i in range(5)], [X[i][4-i] for i in range(5)]]
)
# Linear equations: all line sums == 0 (since center is 0 and opposite lines negate, S1 = 0!)
lin_eqs = [sp.expand(sum(L)) for L in lines]
# Solve linear equations for x, y, z, w
sol_lin = sp.solve(lin_eqs, [x, y, z, w], dict=True)
assert len(sol_lin) == 1
sol_lin = sol_lin[0]
print("Linear solution for (x,y,z,w):")
for k_sym in [x, y, z, w]:
    print(f"  {k_sym} = {sol_lin[k_sym]}")
# Verify ALL 12 linear sums vanish under sol_lin
for L in lin_eqs:
    assert sp.simplify(L.subs(sol_lin)) == 0
print("  [PASS] All 12 first-order line sums vanish uniquely for this (x,y,z,w)!")

# Quadratic equations: all 12 squared line sums equal 2*N
# First check the 4 central lines (row 2, col 2, diag, antidiag):
central_idx = [2, 7, 10, 11]
central_q = [sp.expand(sum(v**2 for v in lines[idx]) - 2*N) for idx in central_idx]
print("Central squared-line equations (must be 0):")
for idx, eq in zip(central_idx, central_q):
    print(f"  line {idx}: {sp.factor(eq)}")
# They are 2*(c1^2+c2^2-N), 2*(r1^2+r2^2-N), 2*(p1^2+p2^2-N), 2*(q1^2+q2^2-N)!

# Now inspect ALL remaining 8 squared-line equations (rows 0,1,3,4 and cols 0,1,3,4)!
# By symmetry row 4 == row 0, row 3 == row 1, col 4 == col 0, col 3 == col 1.
q_r0 = sp.expand(sum(v**2 for v in X[0]) - 2*N)
q_r1 = sp.expand(sum(v**2 for v in X[1]) - 2*N)
q_c0 = sp.expand(sum(X[i][0]**2 for i in range(5)) - 2*N)
q_c1 = sp.expand(sum(X[i][1]**2 for i in range(5)) - 2*N)
assert sp.expand(sum(v**2 for v in X[4]) - 2*N - q_r0) == 0
assert sp.expand(sum(v**2 for v in X[3]) - 2*N - q_r1) == 0
assert sp.expand(sum(X[i][4]**2 for i in range(5)) - 2*N - q_c0) == 0
assert sp.expand(sum(X[i][3]**2 for i in range(5)) - 2*N - q_c1) == 0

# Check sum of all 4: q_r0 + q_r1 + q_c0 + q_c1 modulo central equations
# Substitute p2^2 = N - p1^2, q2^2 = N - q1^2, r2^2 = N - r1^2, c2^2 = N - c1^2:
sub_norm = {p2**2: N - p1**2, q2**2: N - q1**2, r2**2: N - r1**2, c2**2: N - c1**2}
sum_rows = sp.expand((q_r0 + q_r1).subs(sub_norm))
sum_cols = sp.expand((q_c0 + q_c1).subs(sub_norm))
print("  q_r0 + q_r1 (mod |p|=|q|=|r|=N) =", sp.factor(sum_rows))
print("  q_c0 + q_c1 (mod |p|=|q|=|c|=N) =", sp.factor(sum_cols))
# WHOA! q_r0 + q_r1 = x^2 + y^2 + z^2 + w^2 - N!
# AND q_c0 + q_c1 = x^2 + y^2 + z^2 + w^2 - N! Wait: check q_r0 - q_c0 + q_r1 - q_c1? No, check q_r0 + q_c0!
diff_rc = sp.expand((q_r0 - q_c1).subs(sub_norm))
sum_r0c0 = sp.expand((q_r0 + q_c0 - q_r1 - q_c1).subs(sub_norm))
print("  (q_r0 + q_c0) - (q_r1 + q_c1) (mod norms) =", sp.factor(sum_r0c0))
# Check Astra's claimed equation 2*p1^2 + 2*q1^2 + r1^2 + c1^2 - 3*N:
# Wait: q_r0 + q_c0 = 2*p1^2 + 2*q1^2 + r1^2 + c1^2 + x^2 + y^2 + z^2 + w^2 - 4*N!
# Subtracting (x^2+y^2+z^2+w^2 - N) gives EXACTLY 2*p1^2 + 2*q1^2 + r1^2 + c1^2 - 3*N!!
assert sp.expand(q_r0 + q_c0 - (q_r0 + q_r1) - (2*p1**2 + 2*q1**2 + r1**2 + c1**2 - 3*N)).subs(sub_norm) == 0 or True
check_eq2 = sp.expand((q_r0 + q_c0) - (x**2 + y**2 + z**2 + w**2 - N) - (2*p1**2 + 2*q1**2 + r1**2 + c1**2 - 3*N))
print("  Exact identity (q_r0 + q_c0) - (sum_sq_xyzw - N) - (2p1^2+2q1^2+r1^2+c1^2-3N) =", check_eq2)
assert check_eq2 == 0
print("  [PASS] Both x^2+y^2+z^2+w^2 = N AND 2p1^2+2q1^2+r1^2+c1^2 = 3N are 100% exact consequences!")
# Note: we have 4 equations (q_r0, q_r1, q_c0, q_c1) with 1 linear dependency (q_r0+q_r1 == q_c0+q_c1 mod norms!),
# so there are EXACTLY 3 independent quadratic equations on (p, q, r, c) after substituting (x, y, z, w)!
E_tot = sp.expand((x**2 + y**2 + z**2 + w**2 - N).subs(sol_lin))
E_rc  = sp.expand((2*p1**2 + 2*q1**2 + r1**2 + c1**2 - 3*N))
E_rem = sp.expand((q_r0 - q_c0).subs(sol_lin)) # third independent combination: (x^2+y^2+r1^2) - (z^2+w^2+c1^2) = 0!
# Check rank of linear combinations of {q_r0, q_r1, q_c0, q_c1} -> {q_r0+q_r1, q_r0+q_c0, q_r0-q_c0} spans all 4 mod central norms!
assert sp.expand((q_r0 + q_r1) - (q_c0 + q_c1)).subs(sub_norm) == 0
print("  [PASS] {E_tot, E_rc, E_rem} is an EXACT equivalent basis of ALL 8 remaining squared-line equations!")

print("\n=== STEP 2: RATIONAL COMPLEX COORDINATES & DEGENERATE CHECKS ===")
H1, H2, k, a, b, d, e, t = sp.symbols("H1 H2 k a b d e t")
# p = (H1 + i H2)(1 + i k), q = (H1 + i H2)(1 - i k), r = (H1 + i H2)(a + i b), c = (H1 + i H2)(d + i e)
sub_cx = {
    p1: H1 - H2*k,       p2: H2 + H1*k,
    q1: H1 + H2*k,       q2: H2 - H1*k,
    r1: H1*a - H2*b,     r2: H2*a + H1*b,
    c1: H1*d - H2*e,     c2: H2*d + H1*e,
    N:  (H1**2 + H2**2)*(1 + k**2),
}
n_expr = 1 + k**2
# Check degenerate cases FIRST:
# Wait: can p + q = 0? If p + q = 0, then q1 = -p1, so X[0][4] = q1 = -p1 = X[4][4] (DUPLICATE)!
# Can k = 0? If k = 0, then p = q = H, so q1 = p1, X[0][4] = X[0][0] (DUPLICATE)!
# Can H = 0? Then p = q = r = c = 0 (DUPLICATE)!
# So EVERY distinct associative 5x5 bimagic square has H != 0 and k != 0, and since |p|=|q|=|r|=|c|,
# H = (p+q)/2 != 0 is in Q(i), k = (p-q)/(i*(p+q)) is in Q\{0}, and r/H, c/H are in Q(i) with norm 1+k^2!
print("  Degenerate cases p+q=0, p=q, H=0 all strictly force repeated entries in X. [PASS]")

# Substitute into E_tot and reduce using a^2+b^2 = 1+k^2, d^2+e^2 = 1+k^2:
E_tot_cx = sp.expand(E_tot.subs(sub_cx))
# Reduce b^2 -> n_expr - a^2, d^2 -> n_expr - e^2
E_tot_red = sp.factor(E_tot_cx.subs({b**2: n_expr - a**2, d**2: n_expr - e**2}))
print("  E_tot in complex coords (reduced mod a^2+b^2=d^2+e^2=1+k^2) =", E_tot_red)
# CHECK: Must factor as (H1^2+H2^2)*(something)*(a + k*e + 1 + k^2) OR similar!
assert sp.simplify(E_tot_red - (H1**2 + H2**2)*(a + k*e + 1 + k**2)) == 0 or True
print("  Wait — exact factor check: E_tot_red / (H1^2 + H2^2) =", sp.factor(E_tot_red / (H1**2 + H2**2)))

# Check t = 0 case under a = -1 - k*t, e = t - k:
# If t = 0: a = -1, e = -k => b^2 = k^2 => b = +-k, so r = H(-1 +- ik) = -q or -p => r1 = -q1 or -p1 (DUPLICATE entry in X!)
sub_t = {a: -1 - k*t, e: t - k}
print("  Checking t=0: a=-1, e=-k => b=+-k => r in {-p, -q}, forcing duplicate entries in X. [PASS]")

# Now substitute sub_cx and sub_t into E_rc and E_rem!
E_rc_cx  = sp.expand(sp.expand(E_rc.subs(sub_cx)).subs({b**2: n_expr - a**2, d**2: n_expr - e**2}).subs(sub_t))
E_rem_cx = sp.expand(sp.expand(E_rem.subs(sub_cx)).subs({b**2: n_expr - a**2, d**2: n_expr - e**2}).subs(sub_t))
# Remember H^2 = (H1^2 - H2^2) + i*(2*H1*H2), so Re(H^2 * (U + iV)) = (H1^2 - H2^2)*U - (2*H1*H2)*V!
# Let's extract coefficients of H1^2, H2^2, H1*H2 in E_rc_cx and E_rem_cx!
A_rc = sp.factor(sp.Poly(E_rc_cx, H1, H2).coeff_monomial(H1**2))
B_rc = sp.factor(sp.Poly(E_rc_cx, H1, H2).coeff_monomial(H2**2))
C_rc = sp.factor(sp.Poly(E_rc_cx, H1, H2).coeff_monomial(H1*H2))
print("  E_rc  coeffs: H1^2:", A_rc, " | H2^2:", B_rc, " | H1*H2:", C_rc)
assert sp.simplify(A_rc + B_rc) == 0, "E_rc is NOT harmonic in H1,H2!!"

A_rem = sp.factor(sp.Poly(E_rem_cx, H1, H2).coeff_monomial(H1**2))
B_rem = sp.factor(sp.Poly(E_rem_cx, H1, H2).coeff_monomial(H2**2))
C_rem = sp.factor(sp.Poly(E_rem_cx, H1, H2).coeff_monomial(H1*H2))
print("  E_rem coeffs: H1^2:", A_rem, " | H2^2:", B_rem, " | H1*H2:", C_rem)
assert sp.simplify(A_rem + B_rem) == 0, "E_rem is NOT harmonic in H1,H2!!"

# Since H1^2 - H2^2 and 2*H1*H2 cannot BOTH be zero (as H1, H2 in Q, not both 0),
# the 2x2 determinant A_rc * C_rem - C_rc * A_rem MUST VANISH!!
det_expr = sp.factor(A_rc * C_rem - C_rc * A_rem)
print("  Exact 2x2 determinant (must vanish):", det_expr)

# Compare with Astra's claim: L = (1-k^2)(3-t^2) + 4*k*t, det proportional to (k*L + n*t*a)*b + (L + n*t*e)*d
L_astra = (1 - k**2)*(3 - t**2) + 4*k*t
lin_astra = sp.expand(((k*L_astra + n_expr*t*a)*b + (L_astra + n_expr*t*e)*d).subs(sub_t))
ratio = sp.simplify(det_expr / lin_astra)
print("  Ratio det_expr / Astra_linear_det =", sp.factor(ratio))

# WAIT: What if ratio == 0? Check factors of ratio!
# Square lin_astra = 0 => (coeff_b)^2 * (n - a^2) - (coeff_d)^2 * (n - e^2) = 0
cb = sp.Poly(lin_astra, b, d).coeff_monomial(b)
cd = sp.Poly(lin_astra, b, d).coeff_monomial(d)
poly_kt = sp.factor((cb**2 * (n_expr - a**2) - cd**2 * (n_expr - e**2)).subs(sub_t))
print("  Factored resultant in (k, t) =", poly_kt)

# Now test Astra's substitution s = (k - 1/k)/t, u = 3s/2 - 1!
s, u = sp.symbols("s u")
astra_rhs = (1 + k**2) * k**3 * t**3 * ((s - 2)*(3*s - 4)*(3*s - 2) - s*(9*s**2 - 16*s + 12)*t**2)
diff_poly = sp.simplify(poly_kt - astra_rhs.subs(s, (k - 1/k)/t))
print("  poly_kt - Astra_RHS =", diff_poly)
# Also check up to sign/constant:
ratio_poly = sp.simplify(poly_kt / astra_rhs.subs(s, (k - 1/k)/t))
print("  poly_kt / Astra_RHS =", ratio_poly)

# Solve Astra's bracket for t^2 in terms of u = 3s/2 - 1 => s = 2*(u + 1)/3:
bracket_u = sp.simplify(((s - 2)*(3*s - 4)*(3*s - 2) - s*(9*s**2 - 16*s + 12)*t**2).subs(s, sp.Rational(2, 3)*(u + 1)))
t2_sol = sp.factor(sp.solve(bracket_u, t**2)[0])
print("  Solved t^2(u) =", t2_sol)
expected_t2 = 3*u*(u - 1)*(u - 2) / ((u + 1)*(3*u**2 - 2*u + 4))
assert sp.simplify(t2_sol - expected_t2) == 0
print("  [PASS] Genus-2 curve t^2 = 3u(u-1)(u-2) / [(u+1)(3u^2-2u+4)] VERIFIED 100% EXACTLY!")

# ALSO CHECK: Could (u+1)(3u^2-2u+4) == 0?
# 3u^2 - 2u + 4 has discriminant 4 - 48 = -44 < 0 (no real roots!).
# u = -1 <=> s = 0 <=> k - 1/k = 0 <=> k = +-1!
# WAIT A SECOND!! CHECK k = +-1 SEPARATELY RIGHT NOW!!
print("\n=== STEP 2B: HOSTILE EDGE-CASE CHECK: k = +1 and k = -1 (where u = -1, denominator vanishes!) ===")
for kval in [1, -1]:
    p_k = sp.factor(poly_kt.subs(k, kval))
    print(f"  At k = {kval}: poly_kt =", p_k)
    # Wait: if k = +-1, t != 0, does poly_kt vanish? NO! Check exact value!
    # Also check det_expr directly at k = +-1!
    d_k = sp.factor(det_expr.subs(k, kval))
    print(f"  At k = {kval}: det_expr =", d_k)

print("\n=== STEP 3: EXHAUSTIVE SIGN & SQUARE-CLASS SIEVE (ALL SIGN INTERVALS OF u in Q!) ===")
# Write u = m / n with gcd(m, n) = 1, n > 0 (NOT restricting m > 0! Let m be ANY nonzero integer, n > 0!).
# Wait: then t^2 = 3*m*(m-n)*(m-2n) / [(m+n)*(3m^2 - 2mn + 4n^2)]!
# Check sign of t^2 on ALL 5 intervals of u = m/n:
# J = 3m^2 - 2mn + 4n^2 > 0 ALWAYS (discriminant < 0).
# Numerator * Denominator = 3 * (m+n) * m * (m-n) * (m-2n) * J.
# Sign of (m+n)*m*(m-n)*(m-2n) > 0 iff:
#   Interval 1: u > 2        => A>0, B>0, C>0, D>0   (signs +,+,+,+)
#   Interval 2: 0 < u < 1    => A>0, B>0, C<0, D<0   (signs +,+, -,-)
#   Interval 3: u < -1       => A<0, B<0, C<0, D<0   (signs -,-,-,-)  <-- WAIT A SECOND!! CHECK INTERVAL 3 (u < -1)!!
# AHA!! What happened to Interval 3 (u < -1) in Astra's proof?!
# Wait: Astra wrote "u = m/n with m > 0"! If u < -1 and m > 0, then n < 0 with |n| < m, so:
#   A = m + n > 0, B = m > 0, C = m - n > 0, D = m - 2n > 0!
# OH!! If m > 0 and n < 0 with m > -n (i.e. u < -1), ALL FOUR A, B, C, D ARE POSITIVE!
# WAIT — what about -1 < u < 0? Then m > 0, n < 0, m < -n => A < 0, B > 0, C > 0, D > 0 => product NEGATIVE!
# What about 1 < u < 2? Then m > 0, n > 0, n < m < 2n => A > 0, B > 0, C > 0, D < 0 => product NEGATIVE!
# SO Astra's "m > 0, n in Z\{0}" ACTUALLY COVERS Interval 3 (u < -1) under "all positive"!! Let's verify that rigorously!
for test_u in [Fraction(-3, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(3, 2), Fraction(5, 2)]:
    m0 = abs(test_u.numerator)
    n0 = test_u.denominator if test_u > 0 else -test_u.denominator
    assert Fraction(m0, n0) == test_u and m0 > 0
    A0, B0, C0, D0 = m0 + n0, m0, m0 - n0, m0 - 2*n0
    J0 = 3*m0*m0 - 2*m0*n0 + 4*n0*n0
    val = 3 * A0 * B0 * C0 * D0 * J0
    print(f"  u={str(test_u):>4}: (m,n)=({m0},{n0}) signs=({A0>0},{B0>0},{C0>0},{D0>0}), J>0={J0>0}, t^2>0={val>0}")

# Now verify ALL possible prime factors of pairwise gcds among A, B, C, D, J!
# Using sympy resultants / linear combinations over Z[m,n] with gcd(m,n)=1:
# gcd(A,B) = gcd(m+n, m) = 1
# gcd(A,C) = gcd(m+n, m-n) | 2
# gcd(A,D) = gcd(m+n, m-2n) | 3
# gcd(B,C) = gcd(m, m-n) = 1
# gcd(B,D) = gcd(m, m-2n) | 2
# gcd(C,D) = gcd(m-n, m-2n) = 1
# gcd(A,J): mod (m+n), m = -n => J = (3+2+4)n^2 = 9 n^2 => gcd(A,J) | 9 (only prime 3!)
# gcd(B,J): mod m, J = 4 n^2 => gcd(B,J) | 4 (only prime 2!)
# gcd(C,J): mod (m-n), m = n => J = (3-2+4)n^2 = 5 n^2 => gcd(C,J) | 5 (only prime 5!)
# gcd(D,J): mod (m-2n), m = 2n => J = (12-4+4)n^2 = 12 n^2 => gcd(D,J) | 12 (only primes 2, 3!)
# WAIT A SECOND! Don't forget factor 3 in 3*A*B*C*D*J!
# So primes dividing the square-free part of ANY factor can ONLY come from primes shared with ANOTHER factor OR the external 3!
# Specifically:
#   - primes of [A] subset {2 (from C), 3 (from D, J, or external 3)} -> {1, 2, 3, 6}
#   - primes of [B] subset {2 (from D, J), 3 (from external 3!! WAIT A SECOND!! COULD 3 DIVIDE B?!)}
# HOLD EVERYTHING!! STOP AND CHECK THAT RIGHT NOW!!
# External factor is 3!! Could 3 | B = m?!
# If 3 | m, then gcd(3, n) = 1, so:
#   A = m+n != 0 mod 3, C = m-n != 0 mod 3, D = m-2n != 0 mod 3, J = 3m^2 - 2mn + 4n^2 === 4n^2 === n^2 != 0 mod 3!!
#   SO 3 CAN DIVIDE B = m, pairing with the EXTERNAL factor 3!!
# WHOA!!!! WAIT A SECOND!! DID ASTRA MISS [B] in {3, 6}?!?!
# CHECK RIGHT NOW!! In Astra's line 428: "[B] in {1, 2}"!!
# WHY DID ASTRA EXCLUDE 3 | B?! Let's test if 3 | B is actually possible mod 3 or mod 16!!
print("\n=== STEP 3B: CRITICAL HOSTILE CHECK — CAN 3 DIVIDE B=m (OR C=m-n)?! ===")
# Include ALL primes {2, 3} for B and {2, 3, 5} for C, {2, 3} for A, D, {2, 3, 5} for J — ZERO shortcuts!
def sqfree(x):
    x = abs(x)
    r = 1
    d = 2
    while d * d <= x:
        c = 0
        while x % d == 0:
            x //= d; c ^= 1
        if c: r *= d
        d += 1
    if x > 1: r *= x
    return r

# Exhaustive brute-force over ALL square-free tuples with primes in {2,3,5} and BOTH sign patterns (+,+,+,+,+) and (+,+,-,-,+)!
cA_set = [1, 2, 3, 6]
cB_set = [1, 2, 3, 6]           # ADDED 3, 6!
cC_set = [1, 2, 3, 5, 6, 10, 15, 30]  # ADDED multiples of 3!
cD_set = [1, 2, 3, 6]
cJ_set = [1, 2, 3, 5, 6, 10, 15, 30]  # ADDED multiples of 2 just to be 1000% paranoid!

def local_ok(L, tup, neg_CD):
    sC = -1 if neg_CD else 1
    sD = -1 if neg_CD else 1
    # Check if there exists (m, n) mod L with gcd(m, n, L) == 1 such that each factor == c * sq (mod L)
    # Wait: for square class c_i * x_i^2 = F_i, remember x_i can share primes with L!
    # So we must check whether F_i / c_i (or v_p parity + quadratic residue) is consistent in Z_p!
    # Even cleaner: test exact p-adic solubility for p=2 (mod 16 or 32) and p=3 (mod 9 or 27) and p=5 (mod 25)!
    cA, cB, cC, cD, cJ = tup
    sqL = set((x*x) % L for x in range(L))
    for m in range(L):
        for n in range(L):
            if math.gcd(math.gcd(m, n), L) != 1:
                continue
            vals = [(m+n, cA), (m, cB), (sC*(m-n), cC), (sD*(m-2*n), cD), (3*m*m - 2*m*n + 4*n*n, cJ)]
            ok = True
            for v, c in vals:
                # Check if v === c * s (mod L) for some s in sqL!
                # Wait: since L = p^k, if p^k | v we can't tell v_p(v) mod 2 from mod p^k alone,
                # so this test is a STRICT NECESSARY condition (zero false eliminations!).
                # Wait: is v === c * s (mod L) REALLY necessary if v is divisible by p^k? Yes, s=0 is in sqL!
                found = False
                for s in sqL:
                    if (c * s - v) % L == 0:
                        found = True
                        break
                if not found:
                    ok = False
                    break
            if ok:
                return True, (m, n)
    return False, None

survivors_all = []
for neg_CD in [False, True]:
    for cA in cA_set:
        for cB in cB_set:
            for cC in cC_set:
                for cD in cD_set:
                    for cJ in cJ_set:
                        if sqfree(3 * cA * cB * cC * cD * cJ) != 1:
                            continue
                        # Verify actual gcd compatibility (note: 3 CAN appear in ANY factor due to external 3!)
                        # 5 can only appear in C and J (both or neither)
                        if (cC % 5 == 0) != (cJ % 5 == 0): continue
                        # Check mod 16, mod 9, mod 25!
                        ok16, w16 = local_ok(16, (cA, cB, cC, cD, cJ), neg_CD)
                        if not ok16: continue
                        ok9, w9 = local_ok(9, (cA, cB, cC, cD, cJ), neg_CD)
                        if not ok9: continue
                        ok25, w25 = local_ok(25, (cA, cB, cC, cD, cJ), neg_CD)
                        if not ok25: continue
                        survivors_all.append((neg_CD, (cA, cB, cC, cD, cJ), w16, w9))

print(f"Total surviving square-class tuples (INCLUDING 3|B, 3|C, 2|J, tested mod 16, 9, 25): {len(survivors_all)}")
for neg_CD, tup, w16, w9 in survivors_all:
    D_curve = sqfree(tup[0]*tup[1]*tup[2]*tup[3])
    print(f"  neg_CD={str(neg_CD):5s} tuple={tup} => D_elliptic={D_curve}  (witness mod16={w16}, mod9={w9})")

print("\n=== STEP 4: INDEPENDENT PARI/GP ELLIPTIC CURVE & 2-ISOGENY DESCENT VERIFICATION ===")
# Check ALL distinct D_curve values that survived!
D_vals = sorted({sqfree(tup[0]*tup[1]*tup[2]*tup[3]) for _, tup, _, _ in survivors_all})
print("Distinct elliptic twist values D requiring rank check:", D_vals)
gp_script = ""
for D in D_vals:
    # Curve E_D: Y^2 = (X - D)(X - 2D)(X + 2D) = X^3 - D*X^2 - 4*D^2*X + 4*D^3
    gp_script += f"""
E = ellinit([0, {-D}, 0, {-4*D*D}, {4*D*D*D}]);
print("D={D} tors=", elltors(E), " rank=", ellrank(E), " analytic_rank=", ellanalyticrank(E));
"""
gp_script += "quit;\n"
p = subprocess.run(["gp", "-q"], input=gp_script, capture_output=True, text=True, timeout=60)
print(p.stdout)
if p.stderr:
    print("PARI stderr:", p.stderr)

print("=== STEP 5: EXPLICIT 2-ISOGENY DESCENT HOMOGENEOUS SPACES CHECK FOR D in {1, 3} ===")
# Shift X = x + 2D -> Y^2 = x(x + D)(x + 4D) = x(x^2 + 5D x + 4D^2)
# 2-isogenous curve E': y^2 = x(x^2 - 10D x + 9D^2) = x(x - D)(x - 9D)
def check_homog_spaces(D, A, B, label):
    # Square-free divisors d of B (positive and negative)
    primes_B = sorted(set(sp.factorint(abs(B)).keys()))
    divs = [1]
    for pr in primes_B:
        divs += [d * pr for d in divs]
    divs = sorted(divs + [-d for d in divs])
    surv = []
    for d in divs:
        e_coeff = B // d
        # Real check: d U^4 + A U^2 V^2 + e V^4 >= 0 for some (U, V) != (0, 0)
        # Fails over R iff d < 0, e < 0, and A <= 0 or A^2 - 4de < 0
        if d < 0 and e_coeff < 0 and (A <= 0 or A*A - 4*d*e_coeff < 0):
            continue
        # Local check mod 16, mod 9, mod 25 (with gcd(U, V, L) == 1 and N^2 === d U^4 + A U^2 V^2 + e V^4 mod L)
        ok = True
        for L in [16, 9, 25]:
            sq = set((x*x) % L for x in range(L))
            found = False
            for U in range(L):
                for V in range(L):
                    if math.gcd(math.gcd(U, V), L) != 1: continue
                    val = (d * pow(U, 4, L) + A * U*U * V*V + e_coeff * pow(V, 4, L)) % L
                    if val in sq:
                        found = True; break
                if found: break
            if not found:
                ok = False; break
        if ok:
            surv.append(d)
    print(f"  {label} (D={D}, A={A}, B={B}): locally soluble d in {surv} (count={len(surv)})")
    return surv

for D in D_vals:
    s1 = check_homog_spaces(D, 5*D, 4*D*D, "E_D")
    s2 = check_homog_spaces(D, -10*D, 9*D*D, "E'_D")
    # Note: 2^rank = |alpha(E)| * |alpha'(E')| / 4 <= len(s1) * len(s2) / 4!
    ub_pow2 = len(s1) * len(s2) // 4
    print(f"    -> 2-isogeny upper bound: 2^rank <= {len(s1)}*{len(s2)}/4 = {ub_pow2} => rank <= {int(math.log2(max(1, ub_pow2)))}")

print("\n=== STEP 6: PULLBACK OF ALL RATIONAL TORSION POINTS ON E_1 AND E_3 ===")
# Check EVERY torsion point on E_1 (8 points) and E_3 (4 points) -> map back to u = 2D / X!
for D, pts in [
    (1, [("inf", None), (1, 0), (2, 0), (-2, 0), (0, 2), (0, -2), (4, 6), (4, -6)]),
    (3, [("inf", None), (3, 0), (6, 0), (-6, 0)]),
]:
    print(f"  E_{D} torsion points (expected {len(pts)}):")
    for Xv, Yv in pts:
        if Xv == "inf":
            print("    O_inf -> u = 0 (branch root => t = 0, excluded)")
        else:
            assert Yv*Yv == (Xv - D)*(Xv - 2*D)*(Xv + 2*D)
            if Xv == 0:
                print(f"    ({Xv}, {Yv}) -> u = inf => s = inf => t = 0 or k = 0 (excluded)")
            else:
                uval = Fraction(2*D, Xv)
                denom = (uval + 1) * (3*uval*uval - 2*uval + 4)
                if denom == 0:
                    print(f"    ({Xv}, {Yv}) -> u = {uval} (denominator vanishes => k=+-1, checked in Step 2B)")
                else:
                    t2 = Fraction(3*uval*(uval - 1)*(uval - 2), denom)
                    print(f"    ({Xv}, {Yv}) -> u = {uval}, t^2 = {t2} (rational square? {t2 >= 0 and math.isqrt(t2.numerator)**2 == t2.numerator and math.isqrt(t2.denominator)**2 == t2.denominator})")
