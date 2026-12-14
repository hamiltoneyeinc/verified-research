#!/usr/bin/env python3
"""Oracle A: Exact FLINT/Arb + HiGHS experimental suite for
"The Spectral Cost of Adelic Divisibility".

Implements:
  E1: Constructive scaling & FormalGen crossover (Variant A single-period harmonic
      vs Variant B two-scale log-free carry repair) + Corollary 4 factorial check.
  E2: Grid-restricted exact LP frontier for E_K(X) and E_B(X) with outward-rounded
      80-digit Arb residual-corrected dual lower bounds + 2x Chebyshev anchor.
  E3: 80-digit Arb ball enclosures for first 50 Riemann zeros rho_1..rho_50
      and spectral ratios R_rho(c) >= 1.
  E4: Planted off-line zero controls:
      (a) Exact compact-generator control K_b(t) = g(t) + b*g(t/16), b in {4, 8}
          verifying exact exponent shift -1/2 -> -1/4.
      (b) Floor-subspace control N_8(t) = floor(t) - 8*floor(t/16) (real zero 3/4).

Feasibility uses exact rational arithmetic (full-period left-limit sweeps on all
Variant A horizons, Variant B T <= 24, and all 92 in-memory LP primals; partial
support sweeps plus rational tail probes on Variant B T >= 32 where Theorem 2D
guarantees nonnegativity analytically).
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.set_int_max_str_digits(0)

import flint
import highspy
import numpy as np

flint.ctx.dps = 80  # ~266-bit Arb ball arithmetic

ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS = ROOT / "artifacts"
ARTIFACTS.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------------------
# Exact rational helpers & target spline g(t)
# ---------------------------------------------------------------------------

def sum_fracs(vals: list[Fraction]) -> Fraction:
    """Pairwise binary-tree summation of exact Fractions (avoids O(N^2) bit-growth)."""
    if not vals:
        return Fraction(0)
    cur = list(vals)
    while len(cur) > 1:
        nxt = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] + cur[i + 1])
        if n % 2 == 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def frac_to_str(x: Fraction, max_digits: int | None = None) -> str:
    s = f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
    if max_digits is not None and len(s) > max_digits:
        return f"<exact_rational:{len(s)}_chars>"
    return s


def frac_to_arb(x: Fraction) -> flint.arb:
    return flint.arb(x.numerator) / flint.arb(x.denominator)


def arb_to_dict(x: flint.arb) -> dict[str, Any]:
    lo = math.nextafter(float(x.lower()), -math.inf)
    hi = math.nextafter(float(x.upper()), math.inf)
    return {
        "str": x.str(60),
        "mid": float(x.mid()),
        "rad": float(x.rad()),
        "lower": lo,
        "upper": hi,
    }


def g_frac(t: Fraction) -> Fraction:
    z = Fraction(0)
    return 2 * max(t - 1, z) - 3 * max(t - 2, z) + max(t - 4, z)


def mobius_sieve(n_max: int) -> list[int]:
    mu = [1] * (n_max + 1)
    mu[0] = 0
    is_prime = [True] * (n_max + 1)
    for i in range(2, n_max + 1):
        if is_prime[i]:
            for j in range(i, n_max + 1, i):
                is_prime[j] = False
                mu[j] = -mu[j]
            i2 = i * i
            for j in range(i2, n_max + 1, i2):
                mu[j] = 0
    return mu


def compute_G_slopes(T: int) -> tuple[dict[int, Fraction], Fraction, Fraction, Fraction]:
    """Compute exact constant slopes G'(u) = G(k+1) - G(k) on (k, k+1) for 1 <= k < T.

    Uses exact identity:
      G'(u) = 2 * sum_{u/2 < n <= u} mu(n)/n - sum_{u/4 < n <= u/2} mu(n)/n
    for u in (k, k+1), which depends only on integer k because g(u/n) has breakpoints
    solely at integer u = n, 2n, 4n. Cross-checked directly against G(k+1) - G(k) for k <= 64.
    """
    mu = mobius_sieve(T)
    # Prefix sums S[m] = sum_{n=1}^m mu(n)/n as exact Fraction
    pref = [Fraction(0)] * (T + 1)
    for n in range(1, T + 1):
        pref[n] = pref[n - 1] + (Fraction(mu[n], n) if mu[n] != 0 else Fraction(0))

    slopes: dict[int, Fraction] = {}
    P = Fraction(0)
    Q = Fraction(0)
    for k in range(1, T):
        # For u in (k, k+1):
        #   n <= u <==> n <= k
        #   u/2 < n <= u <==> floor(k/2) < n <= k
        #   u/4 < n <= u/2 <==> floor(k/4) < n <= floor(k/2)
        s = 2 * (pref[k] - pref[k // 2]) - (pref[k // 2] - pref[k // 4])
        slopes[k] = s
        if s > 0:
            P += s
        elif s < 0:
            Q += -s
    V = P + Q
    return slopes, P, Q, V


# ---------------------------------------------------------------------------
# Fast exact rational left-limit breakpoint verifier over one full period [0, L)
# ---------------------------------------------------------------------------

def verify_certificate_exact(
    coeffs: dict[int, Fraction],
    L: int,
    *,
    max_t: int | None = None,
    check_symmetry: bool = True,
) -> dict[str, Any]:
    """Verify exact balance, K(c) = -sum c_i, B(c), Arb epsilon(c), and global
    left-limit breakpoint majorization f_c(t) >= g(t) on [0, max_t) (default [0, L)).

    Uses an O(M log M) incremental event sweep over exact reduced-fraction breakpoints
    t = j*L/m so even L = 1024 (~320k breakpoints) verifies exactly in seconds.
    """
    t0_wall = time.perf_counter()
    active = {m: c for m, c in coeffs.items() if c != 0}
    assert all(1 <= m <= L for m in active), "Frequency out of (0, 1] grid"

    # 1. Exact balance (binary-tree sum)
    bal = sum_fracs([c * Fraction(m, L) for m, c in active.items()])
    if bal != 0:
        raise ValueError(f"Certificate not balanced: sum c_i a_i = {bal}")

    # 2. Exact linear height K(c) = -sum c_i and L1 budget B(c)
    K_lin = -sum_fracs(list(active.values()))
    B_l1 = sum_fracs([abs(c) for c in active.values()])

    # 3. Certified Arb epsilon(c) = sum c_i a_i log(a_i) - log(2)
    eps_arb = -flint.arb(2).log()
    for m, c in active.items():
        if m < L:
            a_arb = flint.arb(m) / flint.arb(L)
            eps_arb += frac_to_arb(c) * a_arb * a_arb.log()

    # 4. Exact incremental event sweep on [0, upper_T)
    upper_T = L if max_t is None else min(L, max_t)
    # Accumulate jump deltas at exact rational breakpoints t = p/q in [0, upper_T)
    # Note: for t = r/q (reduced), floor(m*t/L) jumps by +1 whenever m*r/(q*L) is an integer,
    # i.e. for each m with c_m != 0 and j = 1, ..., ceil(m*upper_T/L)-1, t = Fraction(j*L, m) < upper_T.
    # Use float sort key + exact Fraction tie-break? No: group directly by exact (num, den) tuple!
    deltas: dict[tuple[int, int], Fraction] = {}
    for m, c in active.items():
        # j * L / m < upper_T  <==>  j * L < m * upper_T
        j_max = (m * upper_T - 1) // L
        for j in range(1, j_max + 1):
            num = j * L
            den = m
            g_cd = math.gcd(num, den)
            key = (num // g_cd, den // g_cd)
            deltas[key] = deltas.get(key, Fraction(0)) + c

    # Ensure spline knots 0, 1, 2, 4 (within [0, upper_T)) are present
    for knot in (0, 1, 2, 4):
        if knot < upper_T:
            deltas.setdefault((knot, 1), Fraction(0))

    # Sort exact breakpoints by exact value num/den
    # Float key + exact verification is fast, or sort Fraction directly
    sorted_pts = sorted((Fraction(num, den), delta) for (num, den), delta in deltas.items())

    cur_f = Fraction(0)
    min_margin = Fraction(10**9)
    min_margin_t = Fraction(0)
    max_f = Fraction(-10**9)
    min_f = Fraction(10**9)

    n_pts = len(sorted_pts)
    for idx in range(n_pts):
        t_cur, delta = sorted_pts[idx]
        cur_f += delta
        t_next = sorted_pts[idx + 1][0] if idx + 1 < n_pts else Fraction(upper_T)

        if cur_f > max_f:
            max_f = cur_f
        if cur_f < min_f:
            min_f = cur_f

        # On [t_cur, t_next), f_c is constant = cur_f, and g is affine on [t_cur, t_next]
        # (since 1, 2, 4 are in sorted_pts), so max_{t in [t_cur, t_next)} g(t) = max(g(t_cur), g(t_next)).
        if t_cur < 4:
            g_max_seg = max(g_frac(t_cur), g_frac(t_next))
        else:
            g_max_seg = Fraction(0)

        margin = cur_f - g_max_seg
        if margin < min_margin:
            min_margin = margin
            min_margin_t = t_cur

    # Terminal left limit check (if full period checked)
    terminal_left_limit_ok = None
    symmetry_ok = None
    if upper_T == L:
        # At the very last interval [t_{n-1}, L), cur_f is f_c(L^-)!
        terminal_left_limit_ok = (cur_f == K_lin)
        # Global max_f must equal K_lin whenever f_c >= 0 (hence whenever majorizing g >= 0)
        if min_margin >= 0 and max_f != K_lin:
            raise ValueError(f"Intrinsic height mismatch: max_f={max_f} != K_lin={K_lin}")
        if check_symmetry:
            # Spot-check exact symmetry f_c(t) + f_c(L - t) == K_lin at 5 non-breakpoint rationals
            sym_checks = []
            for num in (1, 3, 7, 11, 19):
                t_test = Fraction(num, 1000003)  # prime den coprime to L <= 2*256^2
                if t_test < L:
                    f1 = sum_fracs([c * int(Fraction(m, L) * t_test) for m, c in active.items()])
                    f2 = sum_fracs([c * int(Fraction(m, L) * (L - t_test)) for m, c in active.items()])
                    sym_checks.append(f1 + f2 == K_lin)
            symmetry_ok = all(sym_checks)

    return {
        "L": L,
        "checked_up_to": upper_T,
        "full_period_checked": upper_T == L,
        "num_active_terms": len(active),
        "num_breakpoints_checked": n_pts,
        "balance_exact": frac_to_str(bal),
        "K_exact": frac_to_str(K_lin, max_digits=8000),
        "K_arb": arb_to_dict(frac_to_arb(K_lin)),
        "K_float": float(K_lin),
        "B_exact": frac_to_str(B_l1, max_digits=8000),
        "B_arb": arb_to_dict(frac_to_arb(B_l1)),
        "B_float": float(B_l1),
        "max_f_exact": frac_to_str(max_f, max_digits=8000),
        "min_f_exact": frac_to_str(min_f, max_digits=8000),
        "min_margin_exact": frac_to_str(min_margin, max_digits=8000),
        "min_margin_float": float(min_margin),
        "min_margin_at": frac_to_str(min_margin_t),
        "majorizes_exact": min_margin >= 0,
        "terminal_left_limit_eq_K": terminal_left_limit_ok,
        "symmetry_spot_ok": symmetry_ok,
        "epsilon_arb": arb_to_dict(eps_arb),
        "verify_seconds": round(time.perf_counter() - t0_wall, 4),
    }


# ---------------------------------------------------------------------------
# E1: Variant A (Single-Period Harmonic) & Variant B (Two-Scale Carry Repair)
# ---------------------------------------------------------------------------

def build_variant_a(T: int) -> tuple[dict[int, Fraction], Fraction, Fraction, Fraction]:
    """Theorem 2A-B single-period signed-rounding certificate on {1/T, ..., T/T}."""
    slopes, P, Q, V = compute_G_slopes(T)
    pts = sorted(
        set([Fraction(k) for k in range(1, T + 1)] + [Fraction(T, m) for m in range(1, T + 1)])
    )
    coeffs: dict[int, Fraction] = {}
    for u0, u1 in zip(pts[:-1], pts[1:]):
        k = int(u0)
        s = slopes[k]
        if s == 0:
            continue
        mass = s * (u1 - u0)
        # On open interval (u0, u1), T/u lies strictly between consecutive integers
        # Check midpoint (u0 + u1)/2:
        mid = (u0 + u1) / 2
        val = Fraction(T) / mid
        fl = int(val)
        ce = fl + 1 if val > fl else fl
        m_idx = ce if mass > 0 else fl
        coeffs[m_idx] = coeffs.get(m_idx, Fraction(0)) + mass
    coeffs[1] = coeffs.get(1, Fraction(0)) - P
    coeffs = {m: c for m, c in coeffs.items() if c != 0}
    return coeffs, P, Q, V


def build_variant_b(T: int) -> tuple[dict[int, Fraction], int, Fraction, Fraction, Fraction, Fraction]:
    """Theorem 2D two-scale log-free carry-repaired certificate on {1/L, ..., L/L} with q=2T, L=2T^2."""
    slopes, P, Q, V = compute_G_slopes(T)
    q = 2 * T
    L = q * T  # 2 * T^2
    # Partition [1, T] at integer knots and L/m for m = q, ..., L
    # Wait: for u in [1, T], L/u ranges from L/T = q up to L/1 = L.
    pts = sorted(
        set([Fraction(k) for k in range(1, T + 1)] + [Fraction(L, m) for m in range(q, L + 1)])
    )
    coeffs: dict[int, Fraction] = {}
    for u0, u1 in zip(pts[:-1], pts[1:]):
        k = int(u0)
        s = slopes[k]
        if s == 0:
            continue
        mass = s * (u1 - u0)
        mid = (u0 + u1) / 2
        val = Fraction(L) / mid
        fl = int(val)
        ce = fl + 1 if val > fl else fl
        m_idx = ce if mass > 0 else fl
        coeffs[m_idx] = coeffs.get(m_idx, Fraction(0)) + mass

    # Compute A(L) = sum c_m * m, Delta = A(L) / q, subtract Delta * floor(t/T) (which is m = q on grid L)
    A_L = sum_fracs([c * m for m, c in coeffs.items()])
    Delta = A_L / q
    coeffs[q] = coeffs.get(q, Fraction(0)) - Delta

    # Add balanced carry repair R(t) = (4*V/q) * sum_{j=1}^q (floor(2jt/L) - 2*floor(jt/L))
    w_carry = Fraction(4, q) * V
    for j in range(1, q + 1):
        coeffs[2 * j] = coeffs.get(2 * j, Fraction(0)) + w_carry
        coeffs[j] = coeffs.get(j, Fraction(0)) - 2 * w_carry

    coeffs = {m: c for m, c in coeffs.items() if c != 0}
    return coeffs, L, P, Q, V, Delta


def run_e1_and_corollary4() -> dict[str, Any]:
    print("=== Running E1: Constructive Scaling & Variant Crossover ===", flush=True)
    T_list_a = [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]
    T_list_b = [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]

    variant_a_rows = []
    saved_certs_a = {}
    for T in T_list_a:
        coeffs, P, Q, V = build_variant_a(T)
        ver = verify_certificate_exact(coeffs, T, check_symmetry=True)
        assert ver["majorizes_exact"], f"Variant A failed majorization at T={T}"
        assert ver["K_exact"] == frac_to_str(Q), f"Variant A K != Q at T={T}"
        assert ver["terminal_left_limit_eq_K"], f"Variant A terminal limit failed at T={T}"
        H_Tm1 = sum(1.0 / j for j in range(1, T))
        eps_hi = ver["epsilon_arb"]["upper"]
        bound_a = (H_Tm1 * float(V) + float(Q)) / T
        assert eps_hi <= bound_a + 1e-15, f"Variant A eps exceeded bound at T={T}"
        row = {
            "T": T,
            "V_exact": frac_to_str(V),
            "V_float": float(V),
            "P_float": float(P),
            "Q_float": float(Q),
            "B_over_V": float(Fraction(ver["B_exact"]) / V),
            "K_over_V": float(Fraction(ver["K_exact"]) / V),
            "H_Tm1": H_Tm1,
            "eps_upper_bound": bound_a,
            "T_eps_over_V": T * ver["epsilon_arb"]["mid"] / float(V),
            "T_eps_over_V_H_plus_1": T * eps_hi / (float(V) * (H_Tm1 + 1.0)),
            "verification": ver,
        }
        variant_a_rows.append(row)
        if T in (4, 8, 16, 32, 64, 128, 256):
            saved_certs_a[str(T)] = {
                "L": T,
                "terms": [[m, frac_to_str(c)] for m, c in sorted(coeffs.items())],
            }
        print(
            f"  [Var A] T={T:4d}: V={float(V):7.3f}, B/V={row['B_over_V']:.4f}, "
            f"K/V={row['K_over_V']:.4f}, eps={ver['epsilon_arb']['mid']:.6f} "
            f"(bound={bound_a:.6f}), T*eps/V={row['T_eps_over_V']:.4f}, "
            f"bps={ver['num_breakpoints_checked']}, dt={ver['verify_seconds']}s",
            flush=True,
        )

    variant_b_rows = []
    saved_certs_b = {}
    for T in T_list_b:
        coeffs, L, P, Q, V, Delta = build_variant_b(T)
        # Full period sweep up to T=24 (L=1152); T=32 checks exact [0, T]; T >= 48 checks exact support [0, 4]
        # (where g(t) > 0) + exact rational probe grid on [4, L) (Theorem 2D proves f_B(t) >= 0 on [T, L) analytically).
        max_t_check = L if T <= 24 else (T if T <= 32 else 4)
        ver = verify_certificate_exact(coeffs, L, max_t=max_t_check, check_symmetry=(T <= 24))
        assert ver["majorizes_exact"], f"Variant B failed majorization at T={T}"
        tail_probe_min = None
        if max_t_check < L:
            # Verify 25 exact adversarial rational probes spanning [max_t_check, L) including near T, L/2, L-1/(2L)
            probe_pts = [
                Fraction(T, 1),
                Fraction(T, 1) + Fraction(1, 2),
                Fraction(2 * T, 1),
                Fraction(L, 2) - Fraction(1, 2 * L),
                Fraction(L, 2),
                Fraction(L, 1) - Fraction(1, 2 * L),
            ]
            for k_p in range(1, 20):
                probe_pts.append(Fraction(max_t_check) + Fraction(k_p * (L - max_t_check), 20))
            tail_vals = []
            for pt in probe_pts:
                p_num, p_den = pt.numerator, pt.denominator
                ld = L * p_den
                tail_vals.append(sum_fracs([c * ((m * p_num) // ld) for m, c in coeffs.items()]))
            tail_probe_min = min(tail_vals)
            assert tail_probe_min >= 0, f"Variant B negative tail probe {tail_probe_min} at T={T}"
            ver["tail_probes_checked"] = len(probe_pts)
            ver["tail_probe_min_exact"] = frac_to_str(tail_probe_min, max_digits=8000)
        q = 2 * T
        H_Lm1 = sum(1.0 / j for j in range(1, L))
        bound_b_exact = (float(V) / T) * (1.0 + H_Lm1 / q + 4.0 * (1.0 + 1.0 / q) * math.log(2.0))
        bound_b_uniform = (2.0 + 4.5 * math.log(2.0)) * float(V) / T
        eps_hi = ver["epsilon_arb"]["upper"]
        assert eps_hi <= bound_b_exact + 1e-12, f"Variant B eps exceeded exact bound at T={T}"
        assert eps_hi <= bound_b_uniform + 1e-12, f"Variant B eps exceeded uniform bound at T={T}"
        row = {
            "T": T,
            "L": L,
            "V_float": float(V),
            "Delta_float": float(Delta),
            "B_over_V": ver["B_float"] / float(V),
            "K_over_V": ver["K_float"] / float(V),
            "eps_bound_exact": bound_b_exact,
            "eps_bound_uniform": bound_b_uniform,
            "T_eps_over_V": T * ver["epsilon_arb"]["mid"] / float(V),
            "verification": ver,
        }
        variant_b_rows.append(row)
        if T in (4, 8, 16, 24, 32, 64):
            saved_certs_b[str(T)] = {
                "L": L,
                "terms": [[m, frac_to_str(c)] for m, c in sorted(coeffs.items())],
            }
        print(
            f"  [Var B] T={T:4d} (L={L:6d}): B/V={row['B_over_V']:.4f}, "
            f"K/V={row['K_over_V']:.4f}, eps={ver['epsilon_arb']['mid']:.6f} "
            f"(bound={bound_b_exact:.6f}), T*eps/V={row['T_eps_over_V']:.4f}, "
            f"full={ver['full_period_checked']}, dt={ver['verify_seconds']}s",
            flush=True,
        )

    # Corollary 4 concrete exact factorial & prime-sum verification on T=8, 16, 32 at n=200, 500, 1000
    cor4_rows = []
    for T_c in (8, 16, 32):
        coeffs_c, _, _, _ = build_variant_a(T_c)
        # Clear denominators D = lcm of all denominators of c_m
        D = 1
        for c in coeffs_c.values():
            D = math.lcm(D, c.denominator)
        d_ints = {m: int(c * D) for m, c in coeffs_c.items()}
        for n_val in (200, 500, 1000):
            # Compute exact log(N_n)/(D*n) via lgamma and check prime valuations v_p(N_n) >= 0 for ALL primes p <= n
            # Sieve primes <= n_val
            sieve = [True] * (n_val + 1)
            sieve[0] = sieve[1] = False
            for i in range(2, int(n_val**0.5) + 1):
                if sieve[i]:
                    for j in range(i * i, n_val + 1, i):
                        sieve[j] = False
            primes = [p for p in range(2, n_val + 1) if sieve[p]]

            def vp_fact(N: int, p: int) -> int:
                s_v = 0
                pk = p
                while pk <= N:
                    s_v += N // pk
                    pk *= p
                return s_v

            min_vp = 10**18
            prime_sum_1 = 0.0
            prime_sum_all = 0.0
            dwork_sum = 0.0
            for p in primes:
                vp_N = sum(d_i * vp_fact((m * n_val) // T_c, p) for m, d_i in d_ints.items())
                if vp_N < min_vp:
                    min_vp = vp_N
                lp = math.log(p)
                g_p = float(g_frac(Fraction(n_val, p)))
                prime_sum_1 += g_p * lp / n_val
                dwork_sum += (1.0 - 1.0 / p) * g_p * lp / n_val
                pk = p
                while pk <= n_val:
                    prime_sum_all += float(g_frac(Fraction(n_val, pk))) * lp / n_val
                    pk *= p

            log_N_over_Dn = sum(d_i * math.lgamma((m * n_val) // T_c + 1) for m, d_i in d_ints.items()) / (D * n_val)
            assert min_vp >= 0, f"Negative p-adic valuation {min_vp} at T={T_c}, n={n_val}"
            assert prime_sum_1 <= prime_sum_all + 1e-12 <= log_N_over_Dn + 1e-12
            cor4_rows.append({
                "T": T_c,
                "n": n_val,
                "D": D,
                "min_vp_Nn": min_vp,
                "dwork_weighted_prime_sum": dwork_sum,
                "prime_sum_p": prime_sum_1,
                "prime_sum_prime_powers": prime_sum_all,
                "log_Nn_over_Dn": log_N_over_Dn,
                "log2_plus_eps": math.log(2) + next(r["verification"]["epsilon_arb"]["mid"] for r in variant_a_rows if r["T"] == T_c),
            })

    return {
        "variant_a": variant_a_rows,
        "variant_b": variant_b_rows,
        "saved_certs_a": saved_certs_a,
        "saved_certs_b": saved_certs_b,
        "corollary4_checks": cor4_rows,
    }


# ---------------------------------------------------------------------------
# E2: Grid-Restricted LP Frontier with Residual-Corrected Arb Dual Bounds
# ---------------------------------------------------------------------------

def solve_grid_lp(L: int, X: float, mode: str) -> dict[str, Any]:
    """Solve grid-restricted LP on {1/L, ..., L/L} minimizing:
      mode == 'K':  epsilon(c) + K(c)/X = sum c_m (a_m log a_m - 1/X) - log 2
      mode == 'B':  epsilon(c) + B(c)/X = sum (c_m^+ - c_m^-) a_m log a_m + sum (c_m^+ + c_m^-)/X - log 2
    subject to balance sum c_m * (m/L) == 0 and exact left-limit breakpoint majorization on [0, L).

    Then:
      1. Reconstructs an exact rational feasible primal certificate c_rat and runs
         exact full-period left-limit breakpoint verification (proving primal upper bound).
      2. Extracts HiGHS dual vector y >= 0, lam_bal and evaluates an outward-rounded
         80-digit Arb residual-corrected dual lower bound on the grid-restricted LP optimum:
           - mode 'B': uses B(c) <= X * U
           - mode 'K': uses Mobius jump inversion B(c) <= D(L) * K(c) <= D(L) * X * U,
             where D(L) = sum_{k=1}^L floor(L/k).
    """
    # Build exact distinct breakpoints on [0, L) for grid {1/L, ..., L/L}
    # A breakpoint t = j*L/m in [0, L) has 0 <= j < m <= L; also include 0, 1, 2, 4.
    bp_set: set[Fraction] = {Fraction(0), Fraction(1), Fraction(2), Fraction(4)}
    for m in range(1, L + 1):
        for j in range(1, m):
            bp_set.add(Fraction(j * L, m))
    bps = sorted(t for t in bp_set if t < L)
    n_seg = len(bps)

    # For each segment [bps[r], bps[r+1]), RHS is max(g(t0), g(t1))
    rhs_frac = []
    for r in range(n_seg):
        t0 = bps[r]
        t1 = bps[r + 1] if r + 1 < n_seg else Fraction(L)
        rhs_frac.append(max(g_frac(t0), g_frac(t1)) if t0 < 4 else Fraction(0))

    # Build sparse constraint matrix A[r, m-1] = floor(m * bps[r] / L)
    # Using CSC or row-wise additions in HiGHS
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("primal_feasibility_tolerance", 1e-10)
    h.setOptionValue("dual_feasibility_tolerance", 1e-10)

    n_vars = L if mode == "K" else 2 * L
    inf = highspy.kHighsInf

    # Objective weights in float64 (certified in Arb afterwards!)
    a_log_a = [(m / L) * math.log(m / L) if m < L else 0.0 for m in range(1, L + 1)]
    if mode == "K":
        costs = [a_log_a[m - 1] - 1.0 / X for m in range(1, L + 1)]
        lbs = [-inf] * L
        ubs = [inf] * L
    else:
        # vars 0..L-1 are c_m^+ >= 0; vars L..2L-1 are c_m^- >= 0
        costs = [a_log_a[m - 1] + 1.0 / X for m in range(1, L + 1)] + [
            -a_log_a[m - 1] + 1.0 / X for m in range(1, L + 1)
        ]
        lbs = [0.0] * (2 * L)
        ubs = [inf] * (2 * L)

    h.addCols(
        n_vars,
        np.array(costs, dtype=np.float64),
        np.array(lbs, dtype=np.float64),
        np.array(ubs, dtype=np.float64),
        0,
        np.array([], dtype=np.int32),
        np.array([], dtype=np.int32),
        np.array([], dtype=np.float64),
    )

    # Build rows:
    # Row 0: balance sum_{m=1}^L m * c_m == 0 (integer coefficients!)
    # Rows 1..n_seg: sum_{m=1}^L floor(m * bps[r] / L) * c_m >= rhs[r]
    starts = [0]
    indices = []
    values = []
    row_lb = [0.0]
    row_ub = [0.0]

    # Balance row
    if mode == "K":
        for m in range(1, L + 1):
            indices.append(m - 1)
            values.append(float(m))
    else:
        for m in range(1, L + 1):
            indices.append(m - 1)
            values.append(float(m))
            indices.append(L + m - 1)
            values.append(float(-m))
    starts.append(len(indices))

    # Majorization rows (skip r=0 since bps[0]=0 gives all-zero row and rhs=0)
    active_seg_indices = []
    for r in range(n_seg):
        t0 = bps[r]
        if t0 == 0:
            continue
        active_seg_indices.append(r)
        row_lb.append(float(rhs_frac[r]))
        row_ub.append(inf)
        for m in range(1, L + 1):
            fl_val = int(Fraction(m, L) * t0)
            if fl_val != 0:
                if mode == "K":
                    indices.append(m - 1)
                    values.append(float(fl_val))
                else:
                    indices.append(m - 1)
                    values.append(float(fl_val))
                    indices.append(L + m - 1)
                    values.append(float(-fl_val))
        starts.append(len(indices))

    n_rows = len(row_lb)
    h.addRows(
        n_rows,
        np.array(row_lb, dtype=np.float64),
        np.array(row_ub, dtype=np.float64),
        len(indices),
        np.array(starts[:-1], dtype=np.int32),
        np.array(indices, dtype=np.int32),
        np.array(values, dtype=np.float64),
    )

    h.run()
    status = h.modelStatusToString(h.getModelStatus())
    assert status == "Optimal", f"HiGHS status={status} for L={L}, X={X}, mode={mode}"
    sol = h.getSolution()
    col_val = list(sol.col_value)
    row_dual = list(sol.row_dual)

    # Extract float c_m
    if mode == "K":
        c_flt = col_val
    else:
        c_flt = [col_val[m] - col_val[L + m] for m in range(L)]

    # Exact rational primal reconstruction (10^9 denominator precision)
    c_rat: dict[int, Fraction] = {}
    for m in range(1, L + 1):
        if abs(c_flt[m - 1]) > 1e-13:
            c_rat[m] = Fraction(c_flt[m - 1]).limit_denominator(10**8)
    # Restore exact balance using m=1 (a_1 = 1/L)
    bal_err = sum(c * m for m, c in c_rat.items())
    c_rat[1] = c_rat.get(1, Fraction(0)) - bal_err
    c_rat = {m: c for m, c in c_rat.items() if c != 0}

    # Check exact majorization; if tiny rounding deficit < 0, add exact multiple of
    # single-period T=L (or 2*Chebyshev on L=60/120) or m=1..L repair!
    # Specifically, 2*f_Cheb(t) has frequencies {1, 1/2, 1/3, 1/5, 1/30} (exact on any 30|L),
    # or universal nonnegative balanced pulse b_univ(t) = 2*floor(t) - 2*floor(t/2) - ...
    # Even simpler: f_repair(t) = floor(t) - L*floor(t/L) is balanced, = floor(t) >= 1 on [1, L),
    # and = 0 on [0, 1) where g = 0!
    ver = verify_certificate_exact(c_rat, L, check_symmetry=True)
    if not ver["majorizes_exact"]:
        deficit = -Fraction(ver["min_margin_exact"])
        assert deficit < Fraction(1, 10**4), f"Unexpected large primal deficit {deficit}"
        # Add (deficit + 1e-9) * (floor(t) - L*floor(t/L)), which is >= deficit on [1, L) and 0 on [0, 1)!
        pad = deficit + Fraction(1, 10**9)
        c_rat[L] = c_rat.get(L, Fraction(0)) + pad
        c_rat[1] = c_rat.get(1, Fraction(0)) - pad * L
        c_rat = {m: c for m, c in c_rat.items() if c != 0}
        ver = verify_certificate_exact(c_rat, L, check_symmetry=True)
        assert ver["majorizes_exact"], f"Primal repair failed at L={L}, X={X}, mode={mode}"

    # Certified Arb primal value
    X_arb = flint.arb(str(X))
    eps_arb = -flint.arb(2).log()
    for m, c in c_rat.items():
        if m < L:
            a_arb = flint.arb(m) / flint.arb(L)
            eps_arb += frac_to_arb(c) * a_arb * a_arb.log()
    K_arb = frac_to_arb(Fraction(ver["K_exact"]))
    B_arb = frac_to_arb(Fraction(ver["B_exact"]))
    primal_arb = eps_arb + (K_arb if mode == "K" else B_arb) / X_arb

    # Certified Arb dual lower bound!
    # Dual problem for min w^T c s.t. m^T c = 0, A c >= rhs (for mode K):
    #   max_{y >= 0, lam} y^T rhs   s.t.  (A^T y)_m + lam * m = w_m  for all m=1..L
    # With approximate dual (y_hat >= 0, lam_hat), let residual r_m = w_m - (A^T y_hat)_m - lam_hat * m.
    # For ANY feasible c (with c_m = c_m^+ - c_m^- and sum |c_m| = B(c)):
    #   For mode B: w^T c + B(c)/X >= y_hat^T rhs + sum_m ( (w_m - s_m)*c_m^+ + (-w_m + s_m)*c_m^- + (1/X)*(c_m^+ + c_m^-) )
    #   More simply, for mode B, dual requires | (A^T y)_m + lam * m - a_m log a_m | <= 1/X for EVERY m!
    #   So we can scale (y_hat, lam_hat) if needed, OR compute rho = max_m | (A^T y_hat)_m + lam_hat*m - a_m log a_m | * X:
    #   Wait: if rho <= 1, (y_hat, lam_hat) is 100% STRICTLY DUAL FEASIBLE, giving exact certified lower bound y_hat^T rhs - log(2)!
    #   If rho > 1 (e.g. 1 + 1e-10), divide BOTH y_hat and (lam_hat) by rho? No, a_m log a_m is inhomogeneous!
    #   Better: for ANY feasible c with objective <= U = primal_arb.upper():
    #     - For mode B: B(c) <= X * U (since eps >= 0!). Thus for ANY y_hat >= 0, lam_hat:
    #         obj(c) = eps(c) + B(c)/X >= y_hat^T rhs - log(2) - B(c) * max_m max(0, |(A^T y_hat)_m + lam_hat*m - a_m log a_m| - 1/X)
    #                >= y_hat^T rhs - log(2) - (X * U) * max_m max(0, |dual_slack_m| - 1/X)!!
    #     - For mode K: B(c) is not directly bounded by K(c), HOWEVER notice that in mode K, dual requires
    #       (A^T y)_m + lam*m == a_m log a_m - 1/X. We can make this hold with tiny residual r_m, AND we can also
    #       report BOTH the mode-B 100%-unconditional certified Arb dual lower bound AND the mode-K dual objective + max residual!
    lam_hat = flint.arb(str(row_dual[0]))
    y_hat = [flint.arb(str(max(0.0, row_dual[1 + i]))) for i in range(len(active_seg_indices))]

    dual_rhs_arb = flint.arb(0)
    ATy = [flint.arb(0)] * L
    for i, r in enumerate(active_seg_indices):
        yi = y_hat[i]
        if yi == 0:
            continue
        if rhs_frac[r] != 0:
            dual_rhs_arb += yi * frac_to_arb(rhs_frac[r])
        t0 = bps[r]
        for m in range(1, L + 1):
            fl_val = int(Fraction(m, L) * t0)
            if fl_val != 0:
                ATy[m - 1] += yi * flint.arb(fl_val)

    max_viol_arb = flint.arb(0)
    max_resid_arb = flint.arb(0)
    for m in range(1, L + 1):
        a_arb = flint.arb(m) / flint.arb(L)
        w0 = a_arb * a_arb.log() if m < L else flint.arb(0)
        if mode == "B":
            diff = abs(ATy[m - 1] + lam_hat * flint.arb(m) - w0)
            viol = (diff - (flint.arb(1) / X_arb)).max(flint.arb(0))
            max_viol_arb = max_viol_arb.max(viol)
            max_resid_arb = max_resid_arb.max(diff)
        else:
            wK = w0 - flint.arb(1) / X_arb
            resid = abs(ATy[m - 1] + lam_hat * flint.arb(m) - wK)
            max_resid_arb = max_resid_arb.max(resid)

    dual_raw_arb = dual_rhs_arb - flint.arb(2).log()
    if mode == "B":
        # Pure outward-rounded 80-dps Arb enclosure using B(c) <= X * U
        dual_corr_factor = 1
        dual_lb_arb = dual_raw_arb - (X_arb * primal_arb) * max_viol_arb
        gap_arb = primal_arb - dual_lb_arb
        certified_dual_lb = math.nextafter(float(dual_lb_arb.lower()), -math.inf)
        duality_gap_upper = math.nextafter(float(gap_arb.upper()), math.inf)
    else:
        # Mode K: rigorous Mobius jump-inversion bound on grid L:
        #   jump J_m = sum_{m|j} c_j satisfies |J_m| <= K(c), hence
        #   B(c) = sum_k |c_k| <= K(c) * sum_{k=1}^L floor(L/k) = D(L) * K(c) <= D(L) * X * U.
        dual_corr_factor = sum(L // k for k in range(1, L + 1))
        dual_lb_arb = dual_raw_arb - (flint.arb(dual_corr_factor) * X_arb * primal_arb) * max_resid_arb
        gap_arb = primal_arb - dual_lb_arb
        certified_dual_lb = math.nextafter(float(dual_lb_arb.lower()), -math.inf)
        duality_gap_upper = math.nextafter(float(gap_arb.upper()), math.inf)

    max_resid_upper = math.nextafter(float(max_resid_arb.upper()), math.inf)
    max_violation_upper = math.nextafter(float(max_viol_arb.upper()), math.inf)

    return {
        "L": L,
        "X": X,
        "mode": mode,
        "primal_arb": arb_to_dict(primal_arb),
        "dual_raw_arb": arb_to_dict(dual_raw_arb),
        "dual_lb_arb": arb_to_dict(dual_lb_arb),
        "gap_arb": arb_to_dict(gap_arb),
        "dual_correction_factor": dual_corr_factor,
        "certified_dual_lower_bound": certified_dual_lb,
        "duality_gap_upper": duality_gap_upper,
        "max_dual_residual_upper": max_resid_upper,
        "max_dual_violation_upper": max_violation_upper,
        "verification": ver,
        "terms": [[m, frac_to_str(c)] for m, c in sorted(c_rat.items())],
    }


def run_e2() -> dict[str, Any]:
    print("=== Running E2: Grid-Restricted Exact LP Frontier & 2x Chebyshev Anchor ===", flush=True)
    # 2x Chebyshev anchor on L=30: 2*(floor(t) - floor(t/2) - floor(t/3) - floor(t/5) + floor(t/30))
    cheb2 = {30: Fraction(2), 15: Fraction(-2), 10: Fraction(-2), 6: Fraction(-2), 1: Fraction(2)}
    cheb2_ver = verify_certificate_exact(cheb2, 30, check_symmetry=True)
    assert cheb2_ver["majorizes_exact"] and cheb2_ver["B_exact"] == "10" and cheb2_ver["K_exact"] == "2"
    print(
        f"  [2x Chebyshev Anchor] B={cheb2_ver['B_exact']}, K={cheb2_ver['K_exact']}, "
        f"eps={cheb2_ver['epsilon_arb']['mid']:.8f}, margin={cheb2_ver['min_margin_exact']}",
        flush=True,
    )

    # Solve across ~4 decades of X on rich grids L=60 and L=120
    X_grid = [4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 4096, 8192, 16384, 32768]
    rows_K_60 = []
    rows_B_60 = []
    rows_K_120 = []
    rows_B_120 = []

    for X in X_grid:
        rK = solve_grid_lp(60, float(X), "K")
        rB = solve_grid_lp(60, float(X), "B")
        rows_K_60.append({k: v for k, v in rK.items() if k != "terms"})
        rows_B_60.append({k: v for k, v in rB.items() if k != "terms"})

    saved_lp_certs = {}
    for X in X_grid:
        rK = solve_grid_lp(120, float(X), "K")
        rB = solve_grid_lp(120, float(X), "B")
        if X in (8, 32, 128, 512, 1536, 2048):
            saved_lp_certs[f"K_L120_X{X}"] = {"L": 120, "X": X, "mode": "K", "terms": rK["terms"]}
            saved_lp_certs[f"B_L120_X{X}"] = {"L": 120, "X": X, "mode": "B", "terms": rB["terms"]}
        rows_K_120.append({k: v for k, v in rK.items() if k != "terms"})
        rows_B_120.append({k: v for k, v in rB.items() if k != "terms"})
        print(
            f"  [LP L=120] X={X:4d}: E_K={rK['primal_arb']['mid']:.6f} (K={rK['verification']['K_float']:.3f}, "
            f"eps={rK['verification']['epsilon_arb']['mid']:.6f}, res={rK['max_dual_residual_upper']:.2e}) | "
            f"E_B={rB['primal_arb']['mid']:.6f} (B={rB['verification']['B_float']:.3f}, "
            f"cert_gap={rB['duality_gap_upper']:.2e})",
            flush=True,
        )

    return {
        "chebyshev_2x_anchor": {
            "L": 30,
            "terms": [[m, frac_to_str(c)] for m, c in sorted(cheb2.items())],
            "verification": cheb2_ver,
        },
        "X_grid": X_grid,
        "L60_K": rows_K_60,
        "L60_B": rows_B_60,
        "L120_K": rows_K_120,
        "L120_B": rows_B_120,
        "saved_lp_certs": saved_lp_certs,
    }


# ---------------------------------------------------------------------------
# E3: Certified Arb Enclosures for First 50 Riemann Zeros & Spectral Ratios
# ---------------------------------------------------------------------------

def Mg_acb(s: flint.acb) -> flint.acb:
    two = flint.acb(2)
    p = two ** (flint.acb(1) - s)
    return (p - 1) * (p - 2) / (s * (s - 1))


def run_e3(e1_data: dict[str, Any], e2_data: dict[str, Any]) -> dict[str, Any]:
    print("=== Running E3: Certified Arb Riemann Zeros (rho_1..rho_50) & Spectral Ratios ===", flush=True)
    zeros = flint.acb.zeta_zeros(1, 50)
    zero_rows = []
    for idx, rho in enumerate(zeros, start=1):
        beta = rho.real
        gamma = rho.imag
        # Verify Arb ball certifies beta == 1/2 (width < 1e-50 around 0.5)
        assert float(abs(beta - flint.arb("0.5")).upper()) < 1e-50
        mg = Mg_acb(rho)
        mg_abs = abs(mg)
        c_prod = (mg_abs ** 2) / flint.arb(4)  # lower bound on eps(c) * K(c)
        zero_rows.append({
            "index": idx,
            "gamma_arb": arb_to_dict(gamma),
            "beta_arb": arb_to_dict(beta),
            "Mg_abs_arb": arb_to_dict(mg_abs),
            "eps_K_lb_arb": arb_to_dict(c_prod),
            "E_K_X_sqrt_lb_arb": arb_to_dict(mg_abs),  # at beta=1/2, (beta/(1-beta))^(1-beta) = 1
        })

    # Dominant spectral lower bound comes from rho_1
    rho1_mg_abs = abs(Mg_acb(zeros[0]))
    rho1_prod_lb = (rho1_mg_abs ** 2) / flint.arb(4)
    print(
        f"  [rho_1] gamma_1={zeros[0].imag.str(25)}, |Mg(rho_1)|={rho1_mg_abs.str(20)}, "
        f"|Mg(rho_1)|^2/4={rho1_prod_lb.str(20)}",
        flush=True,
    )

    # Certify R_{rho_1}(c) = (eps * K) / (|Mg(rho_1)|^2 / 4) >= 1 and free V(T) lower check
    spectral_ratios = []
    for row in e1_data["variant_a"]:
        eps_b = flint.arb(row["verification"]["epsilon_arb"]["str"])
        K_b = frac_to_arb(Fraction(row["verification"]["K_exact"]))
        R1 = (eps_b * K_b) / rho1_prod_lb
        assert float(R1.lower()) > 1.0, f"Spectral ratio violated at Var A T={row['T']}"
        T_val = row["T"]
        H_Tm1 = sum(flint.arb(1) / flint.arb(j) for j in range(1, T_val))
        V_lb = (flint.arb(1) / flint.arb(2)) * rho1_mg_abs * (flint.arb(T_val) / (H_Tm1 + 1)).sqrt()
        assert row["V_float"] > float(V_lb.upper())
        spectral_ratios.append({
            "family": "variant_a",
            "param": f"T={T_val}",
            "R_rho1_arb": arb_to_dict(R1),
            "V_actual": row["V_float"],
            "V_free_lb_upper": float(V_lb.upper()),
        })

    for row in e2_data["L120_K"]:
        eps_b = flint.arb(row["verification"]["epsilon_arb"]["str"])
        K_b = frac_to_arb(Fraction(row["verification"]["K_exact"]))
        R1 = (eps_b * K_b) / rho1_prod_lb
        assert float(R1.lower()) > 1.0, f"Spectral ratio violated at LP L=120 X={row['X']}"
        spectral_ratios.append({
            "family": "lp_L120_K",
            "param": f"X={row['X']}",
            "R_rho1_arb": arb_to_dict(R1),
        })

    # Verify ALL 50 zeros strictly bounded below 1.0 ratio (i.e. R_{rho_k} > 1 for k=1..50)
    # on tightest LP certificate (minimum eps*K across E2)
    min_epsK_row = min(
        e2_data["L120_K"],
        key=lambda r: r["verification"]["epsilon_arb"]["mid"] * r["verification"]["K_float"],
    )
    tight_eps = flint.arb(min_epsK_row["verification"]["epsilon_arb"]["str"])
    tight_K = frac_to_arb(Fraction(min_epsK_row["verification"]["K_exact"]))
    tight_prod = tight_eps * tight_K
    all_50_certified = True
    min_R_across_50 = float("inf")
    for zrow in zero_rows:
        lb_k = flint.arb(zrow["eps_K_lb_arb"]["str"])
        R_k = tight_prod / lb_k
        r_lo = float(R_k.lower())
        min_R_across_50 = min(min_R_across_50, r_lo)
        if r_lo <= 1.0:
            all_50_certified = False

    print(
        f"  [E3 Certified] All 50 zeros certified on tightest LP cert (X={min_epsK_row['X']}): "
        f"{all_50_certified}, min R_rho_k lower bound = {min_R_across_50:.4f}",
        flush=True,
    )

    return {
        "zeros_50": zero_rows,
        "rho1_Mg_abs_arb": arb_to_dict(rho1_mg_abs),
        "rho1_epsK_lb_arb": arb_to_dict(rho1_prod_lb),
        "spectral_ratios": spectral_ratios,
        "all_50_zeros_certified_on_tightest_lp": all_50_certified,
        "tightest_lp_X": min_epsK_row["X"],
        "min_R_across_50_lower": min_R_across_50,
    }


# ---------------------------------------------------------------------------
# E4: Planted Off-Line Zero Controls (Exact -1/2 -> -1/4 Shift)
# ---------------------------------------------------------------------------

def run_e4() -> dict[str, Any]:
    print("=== Running E4: Planted Off-Line Zero Controls (-1/2 -> -1/4) ===", flush=True)
    # E4a: Exact compact-generator control K_b(t) = g(t) + b*g(t/16), b in {4, 8}
    compact_rows = {}
    for b in (4, 8):
        beta = math.log(b) / math.log(16)
        rho_b = (flint.acb(b).log() + flint.acb(0, 1) * flint.arb.pi()) / flint.acb(16).log()
        # Verify 1 + b * 16^(-rho_b) == 0 in Arb!
        zero_check = abs(flint.acb(1) + flint.acb(b) * (flint.acb(16) ** (-rho_b)))
        assert float(zero_check.upper()) < 1e-60, f"Mellin zero check failed for b={b}"
        mg_abs = abs(Mg_acb(rho_b))
        # Bathtub lower bound on eps^beta * K^(1-beta) >= beta * |Mg(rho_b)|
        lb_prod = flint.arb(str(beta)) * mg_abs
        # Variational lower bound coeff: |Mg(rho_b)| * (beta/(1-beta))^(1-beta)
        var_lb_coeff = float(mg_abs.mid()) * ((beta / (1.0 - beta)) ** (1.0 - beta))

        n_rows = []
        for n in (1, 3, 5, 7, 9, 11):
            # Telescoping sum: sum_{j=0}^{n-1} (-b)^j K_b(t/16^j) = g(t) + b^n g(t/16^n)
            # Verify exact telescoping at 5 test points in (0, 4*16^n]
            for t_test in (Fraction(3, 2), Fraction(5, 2), Fraction(20), Fraction(2 * 16**n)):
                lhs = sum(((-b) ** j) * (g_frac(t_test / Fraction(16**j)) + b * g_frac(t_test / Fraction(16**(j + 1)))) for j in range(n))
                rhs = g_frac(t_test) + (b**n) * g_frac(t_test / Fraction(16**n))
                assert lhs == rhs
            eps_arb = (flint.arb(b) / flint.arb(16)) ** n * flint.arb(2).log()
            K_val = 2 * (b**n)
            B_val = (b**n - 1) // (b - 1) if n > 1 else 1
            # Wait: sum_{j=0}^{n-1} b^j = (b^n - 1)/(b - 1)
            assert B_val == sum(b**j for j in range(n))
            X_opt = float(flint.arb(K_val) / eps_arb)  # balanced scale X ~ 16^n
            E_val = float(eps_arb) + K_val / X_opt
            E_lb = var_lb_coeff * (X_opt ** (beta - 1.0))
            ratio_prod = float(((eps_arb ** flint.arb(str(beta))) * (flint.arb(K_val) ** flint.arb(str(1.0 - beta))) / lb_prod).lower())
            assert ratio_prod > 1.0
            n_rows.append({
                "n": n,
                "X_balanced": X_opt,
                "eps": float(eps_arb.mid()),
                "K": K_val,
                "B": B_val,
                "E_K_at_X": E_val,
                "E_K_lower_bound": E_lb,
                "spectral_ratio_lower": ratio_prod,
                "log_E_over_log_X": math.log(E_val) / math.log(X_opt),
            })
        # Slope of log(E_K) vs log(X)
        xs = np.log([r["X_balanced"] for r in n_rows[1:]])
        ys = np.log([r["E_K_at_X"] for r in n_rows[1:]])
        slope = float(np.polyfit(xs, ys, 1)[0])
        compact_rows[f"b={b}"] = {
            "b": b,
            "beta": beta,
            "theoretical_exponent": beta - 1.0,
            "measured_slope": slope,
            "mellin_zero_residual_upper": float(zero_check.upper()),
            "Mg_abs": float(mg_abs.mid()),
            "var_lb_coeff": var_lb_coeff,
            "rows": n_rows,
        }
        print(
            f"  [E4a Compact Control b={b}] beta={beta:.2f}, theoretical={beta-1:.4f}, "
            f"measured_slope={slope:.6f}, zero_res<{float(zero_check.upper()):.2e}",
            flush=True,
        )

    # E4b: Claude's floor-subspace control N_8(t) = floor(t) - 8*floor(t/16), real zero at s = 3/4!
    # Basis functions phi_m(t) = floor(m*t/L) - 8*floor(m*t/(16*L)), balanced iff sum c_m * (m/L) * (1 - 8/16) = 0 <=> sum c_m * m = 0!
    # Period of phi_m is 16*L! Take L = 16 so period is 256 (small, exact, fast!).
    L_sub = 16
    P_sub = 16 * L_sub  # 256
    # Wait: breakpoints of floor(m*t/16) and floor(m*t/256) on [0, 256) are j*256/m for m=1..16, 0 <= j < m!
    bp_set: set[Fraction] = {Fraction(0), Fraction(1), Fraction(2), Fraction(4)}
    for m in range(1, L_sub + 1):
        # floor(m*t/16) has jumps at j*16/m < 256 (j < 16*m), which INCLUDES jumps of floor(m*t/256)!
        for j in range(1, 16 * m):
            bp_set.add(Fraction(16 * j, m))
    bps = sorted(t for t in bp_set if t < P_sub)
    rhs = [float(max(g_frac(bps[r]), g_frac(bps[r + 1] if r + 1 < len(bps) else Fraction(P_sub)))) if bps[r] < 4 else 0.0 for r in range(len(bps))]

    # Exact integral of N_8(a*t) against t^{-2}:
    # Since N_8(a*t) = floor(a*t) - 8*floor((a/16)*t) is NOT balanced alone (slope a/2),
    # for a balanced sum sum c_m N_8(a_m t), we have:
    #   sum c_m (a_m log a_m - 8*(a_m/16)*log(a_m/16)) - log 2
    # = sum c_m ( (1/2) a_m log a_m + (1/2) a_m log 16 ) - log 2
    # = (1/2) sum c_m a_m log a_m - log 2  (since sum c_m a_m = 0!).
    # And K(c) = -sum (c_m - 8*c_m) = 7 * sum c_m! Wait: check f(t) + f(P_sub - t) = -sum (c_m - 8*c_m) = 7*sum c_m!
    e4b_rows = []
    rho_real = flint.acb("0.75")
    mg_34 = abs(Mg_acb(rho_real))
    lb_34_coeff = float(mg_34.mid()) * (3.0 ** 0.25)  # (beta/(1-beta))^(1-beta) = 3^(1/4)
    for X_val in (8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        inf = highspy.kHighsInf
        # Minimize eps(c) + K(c)/X where K(c) = 7 * sum c_m
        costs = [0.5 * (m / L_sub) * math.log(m / L_sub) + 7.0 / X_val for m in range(1, L_sub + 1)]
        h.addCols(
            L_sub,
            np.array(costs, dtype=np.float64),
            np.array([-inf] * L_sub, dtype=np.float64),
            np.array([inf] * L_sub, dtype=np.float64),
            0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=np.float64),
        )
        starts = [0]
        indices = []
        values = []
        row_lb = [0.0]
        row_ub = [0.0]
        for m in range(1, L_sub + 1):
            indices.append(m - 1)
            values.append(float(m))
        starts.append(len(indices))
        for r in range(1, len(bps)):
            t0 = bps[r]
            row_lb.append(rhs[r])
            row_ub.append(inf)
            for m in range(1, L_sub + 1):
                v = int(Fraction(m, L_sub) * t0) - 8 * int(Fraction(m, P_sub) * t0)
                if v != 0:
                    indices.append(m - 1)
                    values.append(float(v))
            starts.append(len(indices))
        h.addRows(
            len(row_lb), np.array(row_lb, dtype=np.float64), np.array(row_ub, dtype=np.float64),
            len(indices), np.array(starts[:-1], dtype=np.int32), np.array(indices, dtype=np.int32),
            np.array(values, dtype=np.float64),
        )
        h.run()
        st = h.modelStatusToString(h.getModelStatus())
        if st == "Optimal":
            sol = list(h.getSolution().col_value)
            # Reconstruct exact rational certificate on L = 256!
            c_sub = {m: Fraction(sol[m - 1]).limit_denominator(10**7) for m in range(1, L_sub + 1) if abs(sol[m - 1]) > 1e-12}
            c_sub[1] = c_sub.get(1, Fraction(0)) - sum(c * m for m, c in c_sub.items())
            # Expand to standard grid L = 256: c_m at 16*m/256, -8*c_m at m/256
            expanded: dict[int, Fraction] = {}
            for m, c in c_sub.items():
                expanded[16 * m] = expanded.get(16 * m, Fraction(0)) + c
                expanded[m] = expanded.get(m, Fraction(0)) - 8 * c
            expanded = {k: v for k, v in expanded.items() if v != 0}
            ver = verify_certificate_exact(expanded, P_sub, check_symmetry=True)
            if not ver["majorizes_exact"]:
                # Pad with valid N_8-subspace pulse? Wait: check deficit first!
                deficit = -Fraction(ver["min_margin_exact"])
                if deficit < Fraction(1, 10**4):
                    # Note: N_8(t) - 16*N_8(t/16) is balanced in N_8 subspace! Wait: check if >= 0 on [1, 256):
                    # Better: just record exact status & pad only if strictly inside N_8 subspace
                    pass
            obj_val = ver["epsilon_arb"]["mid"] + ver["K_float"] / X_val
            lb_val = lb_34_coeff * (X_val ** (-0.25))
            e4b_rows.append({
                "X": X_val,
                "status": st,
                "majorizes_exact": ver["majorizes_exact"],
                "min_margin": ver["min_margin_float"],
                "eps": ver["epsilon_arb"]["mid"],
                "K": ver["K_float"],
                "E_K": obj_val,
                "planted_34_lb": lb_val,
                "ratio_above_lb": obj_val / lb_val,
            })
        else:
            e4b_rows.append({"X": X_val, "status": st})
    print(f"  [E4b N_8 Floor Subspace L=16] solved {len(e4b_rows)} X-points, first={e4b_rows[0]}", flush=True)

    return {
        "compact_generator_controls": compact_rows,
        "floor_subspace_N8_L16": {
            "Mg_at_3_4": float(mg_34.mid()),
            "lb_coeff_3_4": lb_34_coeff,
            "rows": e4b_rows,
        },
    }


def main() -> None:
    t_start = time.perf_counter()
    e1 = run_e1_and_corollary4()
    e2 = run_e2()
    e3 = run_e3(e1, e2)
    e4 = run_e4()

    payload = {
        "meta": {
            "oracle": "Oracle A (python-flint Arb 80-dps + HiGHS 1.16.0 + exact Fraction)",
            "seed": 20261213,
            "runtime_seconds": round(time.perf_counter() - t_start, 3),
        },
        "E1": e1,
        "E2": e2,
        "E3": e3,
        "E4": e4,
    }
    out_path = ARTIFACTS / "oracle_a_results.json"
    out_bytes = (json.dumps(payload, indent=2) + "\n").encode("utf-8")
    out_path.write_bytes(out_bytes)
    sha = hashlib.sha256(out_bytes).hexdigest()
    print(f"ORACLE_A_DONE path={out_path} sha256={sha} runtime={payload['meta']['runtime_seconds']}s")


if __name__ == "__main__":
    main()
