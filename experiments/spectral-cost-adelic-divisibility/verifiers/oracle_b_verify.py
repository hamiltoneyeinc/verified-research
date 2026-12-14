#!/usr/bin/env python3
"""Verify the frozen mathematical spec using only Oracle A's published data."""

import sys

sys.set_int_max_str_digits(0)

from fractions import Fraction
from hashlib import sha256
from math import lcm
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import NamedTemporaryFile
from traceback import print_exc
import json

from mpmath import mp
import z3


mp.dps = 80
HERE = Path(__file__).resolve().parent
ARTIFACTS = HERE.parent / "artifacts"
VARIATION_T = (4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512)
SAVED_A = (4, 8, 16, 32, 64, 128, 256)
SAVED_B = (4, 8, 16, 24, 32, 64)
SAVED_X = (8, 32, 128, 512, 1536, 2048)
ODD_N = (1, 3, 5, 7, 9, 11)
KNOTS = (1, 2, 4)


def decimal(value):
    return mp.nstr(value, 80)


def as_mp(value):
    return mp.mpf(value.numerator) / value.denominator


def g(t):
    return max(0, min(2 * (t - 1), 4 - t))


def mellin_g(s):
    # Integrate each affine piece against t**(-s-1).
    return mp.fsum(
        slope * (b ** (1 - s) - a ** (1 - s)) / (1 - s)
        - intercept * (b ** (-s) - a ** (-s)) / s
        for a, b, slope, intercept in ((1, 2, 2, -2), (2, 4, -1, 4))
    )


def gp(source):
    result = run(
        ["gp", "-q", "-f"],
        input="default(realprecision,90);\n" + source + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    if result.stderr:
        raise RuntimeError(result.stderr.strip())
    return [line.split("|") for line in result.stdout.splitlines()]


class Audit:
    def __init__(self):
        self.disagreements = []

    def require(self, condition, item, **details):
        if not condition:
            self.disagreements.append({"item": item, **details})
        return bool(condition)

    def close(self, value, reported, tolerance, item):
        difference = abs(value - mp.mpf(str(reported)))
        self.require(
            difference < mp.mpf(tolerance), item, value=decimal(value),
            reported=reported, absolute_difference=decimal(difference), tolerance=tolerance,
        )
        return decimal(difference)

    def enclosure(self, value, arb, item, allow_midpoint=False, strict_tolerance=None):
        # The numeric JSON fields are binary64 and can collapse the interval.
        printed = arb["str"].strip("[]")
        center, separator, radius = printed.partition("+/-")
        center = mp.mpf(center.strip() or "0")
        radius = mp.mpf(radius.strip()) if separator else mp.mpf(0)
        error = abs(value - center)
        if error < radius and (strict_tolerance is None or error < mp.mpf(strict_tolerance)):
            return "interior"
        if radius == 0 and error == 0 and strict_tolerance is None:
            return "exact"
        if allow_midpoint and error < mp.mpf("1e-50") * max(1, abs(center)):
            return "midpoint_tolerance"
        self.require(False, item, value=decimal(value), arb=arb["str"], error=decimal(error))
        return "outside"


def check_variation(data, audit):
    # A Möbius summand is g(t/d), so its slope carries a factor 1/d.
    # Also reproduce each change of slope using only divisors of the knot.
    lines = gp(r"""
slope(x) = if(x > 1 && x < 2, 2, if(x > 2 && x < 4, -1, 0));
jump(k) = 2*moebius(k)/k - if(k%2==0, 3*moebius(k/2)/(k/2), 0) + if(k%4==0, moebius(k/4)/(k/4), 0);
pvar = 0; qvar = 0; derivative = 0;
for(k=1,511, delta=sum(j=1,k,moebius(j)*slope((2*k+1)/(2*j))/j); derivative+=jump(k); pvar+=max(delta,0); qvar+=max(-delta,0); print(k,"|",delta,"|",derivative,"|",pvar,"|",qvar));
""")
    reported = {r["T"]: r for r in data["E1"]["variant_a"]}
    slopes = {}
    rows = {}
    for k_text, slope, via_jump, p_text, q_text in lines:
        k = int(k_text)
        slopes[k] = slope
        audit.require(slope == via_jump, f"E1.Gprime.({k},{k + 1})", midpoint=slope, divisor_jump=via_jump)
        if k + 1 in VARIATION_T:
            t = k + 1
            p, q = Fraction(p_text), Fraction(q_text)
            saved = reported[t]
            audit.require(str(p + q) == saved["V_exact"], f"E1.V.{t}", value=str(p + q), reported=saved["V_exact"])
            audit.close(as_mp(p), saved["P_float"], "1e-11", f"E1.P.{t}")
            audit.close(as_mp(q), saved["Q_float"], "1e-11", f"E1.Q.{t}")
            rows[t] = {"P": str(p), "Q": str(q), "V": str(p + q)}
    audit.require(set(slopes) == set(range(1, 512)) and set(rows) == set(VARIATION_T), "E1.variation_coverage")
    return {"slopes_on_open_unit_intervals": slopes, "variation": rows}


class Certificate:
    def __init__(self, record):
        self.period = record["L"]
        self.terms = [(m, Fraction(c)) for m, c in record["terms"]]
        if self.period < 4 or any(not 1 <= m <= self.period for m, _ in self.terms):
            raise ValueError("Floor arguments must have rates in (0, 1] and period at least 4")
        self.balance = sum((c * Fraction(m, self.period) for m, c in self.terms), Fraction(0))
        self.height = -sum(c for _, c in self.terms)
        self.budget = sum(abs(c) for _, c in self.terms)
        self.denominator = lcm(*(c.denominator for _, c in self.terms))
        self.weights = [0] * (self.period + 2)
        for m, c in self.terms:
            self.weights[m] += c.numerator * (self.denominator // c.denominator)
        self.suffix = self.weights.copy()
        for m in range(self.period, 0, -1):
            self.suffix[m] += self.suffix[m + 1]

    def epsilon(self):
        rates = ((mp.mpf(m) / self.period, as_mp(c)) for m, c in self.terms)
        return mp.fsum(c * a * mp.log(a) for a, c in rates) - mp.log(2)

    def right(self, x):
        """Direct floor dot product, scaled by the coefficient denominator."""
        p, q = x.as_integer_ratio()
        return sum(weight * (m * p // q) for m, weight in enumerate(self.weights) if weight)

    def right_from_suffixes(self, x):
        # floor(m*x) counts integers j <= m*x. Sum over j first, using
        # the coefficients with m >= ceil(j/x). No breakpoint state is reused.
        p, q = x.as_integer_ratio()
        return sum(self.suffix[(j * q + p - 1) // p] for j in range(1, self.period * p // q + 1))

    def jump(self, x):
        return sum(self.weights[m] for m in range(x.denominator, self.period + 1, x.denominator))


def floor_breakpoints(multipliers, stop):
    points = {Fraction(0), stop}
    for m in multipliers:
        points.update(Fraction(j, m) for j in range(1, int(stop * m) + 1))
    return points


def exact_majorization(c, stop):
    reflected = stop == c.period and c.balance == 0
    limit = Fraction(1, 2) if reflected else Fraction(stop, c.period)
    points = floor_breakpoints((m for m, _ in c.terms), limit)
    for knot in KNOTS:
        x = Fraction(knot, c.period)
        if reflected:
            x = min(x, 1 - x)
        if x <= limit:
            points.add(x)
    height_scaled = int(c.height * c.denominator)
    count = failures = 0
    witness = None
    for x in sorted(points):
        right = c.right_from_suffixes(x)
        left = right - c.jump(x)
        values = [(x, right if x == 0 else min(left, right))]
        if reflected and x != 1 - x:
            # At paired points, each right limit complements the other left limit.
            values.append((1 - x, height_scaled - max(left, right) if x else min(0, height_scaled)))
        for at, minimum in values:
            t = at * c.period
            target = g(t)
            count += 1
            if minimum * target.denominator < target.numerator * c.denominator:
                failures += 1
                if witness is None:
                    witness = {"t": str(t), "margin": str(Fraction(minimum, c.denominator) - target)}
    return {"through": stop, "points": count, "violations": failures, "first_witness": witness}


def broad_probes(c, seed, audit, name):
    rng = Random(seed)
    period = c.period
    step = Fraction(1, 104729)
    probes = {Fraction(4), Fraction(4) + step, period - step, Fraction(period, 2)}
    while len(probes) < 100:
        m = rng.randrange(1, period + 1)
        t = Fraction(period * rng.randrange(1, m + 1), m) + rng.choice((-step, 0, step))
        if 4 <= t < period:
            probes.add(t)
    while len(probes) < 200:
        probes.add(Fraction(rng.randrange(4 * 104729, period * 104729), 104729))
    violations = 0
    for t in sorted(probes):
        x = t / period
        right = c.right(x)
        minimum = min(right, right - c.jump(x))
        if not audit.require(minimum >= 0, f"{name}.probe", t=str(t), f_lower=str(Fraction(minimum, c.denominator))):
            violations += 1
    return {"count": len(probes), "seed": seed, "violations": violations}


def check_certificates(data, audit, certificates):
    e1, e2 = data["E1"], data["E2"]
    groups = []
    for tag, expected in (("a", SAVED_A), ("b", SAVED_B)):
        saved = e1[f"saved_certs_{tag}"]
        audit.require(set(map(int, saved)) == set(expected), f"E1.{tag}.saved_coverage")
        reports = {r["T"]: r["verification"] for r in e1[f"variant_{tag}"]}
        for t, record in saved.items():
            groups.append((f"{tag.upper()}_T{t}", record, reports[int(t)], None))
    anchor = e2["chebyshev_2x_anchor"]
    groups.append(("chebyshev_2x_anchor", anchor, anchor["verification"], None))
    saved_lp = e2["saved_lp_certs"]
    audit.require(
        set(saved_lp) == {f"{mode}_L120_X{x}" for mode in ("K", "B") for x in SAVED_X},
        "E2.saved_coverage",
    )
    for name, record in saved_lp.items():
        report = next(r for r in e2[f"L{record['L']}_{record['mode']}"] if r["X"] == record["X"])
        groups.append((name, record, report["verification"], report))

    results = {}
    for name, record, reported, lp in groups:
        c = Certificate(record)
        certificates[name] = c
        period = c.period
        if name.startswith(("A_T", "B_T")):
            t = int(name.split("_T")[1])
            expected_period = t if name.startswith("A_T") else 2 * t * t
        else:
            expected_period = 120 if lp else 30
        audit.require(period == expected_period, f"{name}.period", value=period, expected=expected_period)
        audit.require(c.balance == 0, f"{name}.balance", value=str(c.balance))
        for metric, value in (("K", c.height), ("B", c.budget)):
            reported_value = reported[f"{metric}_exact"]
            audit.require(value == Fraction(reported_value), f"{name}.{metric}", value=str(value), reported=reported_value)
        stop = {"B_T32": 32, "B_T64": 4}.get(name, period)
        exact = exact_majorization(c, stop)
        audit.require(exact["violations"] == 0, f"{name}.majorization", **exact)
        antisymmetry = []
        for numerator in (52727, 194771, 384721, 691631, 940871):
            x = Fraction(numerator, 999983)
            total = Fraction(c.right(x) + c.right(1 - x), c.denominator)
            agrees = audit.require(total == c.height, f"{name}.antisymmetry", t=str(x * period), total=str(total))
            antisymmetry.append({"t": str(x * period), "passed": agrees})
        epsilon = c.epsilon()
        epsilon_status = audit.enclosure(epsilon, reported["epsilon_arb"], f"{name}.epsilon", allow_midpoint=True)
        result = {
            "period": period, "terms": len(c.terms), "balance": str(c.balance), "K": str(c.height),
            "B": str(c.budget), "epsilon": decimal(epsilon), "epsilon_arb_agreement": epsilon_status,
            "exact_majorization": exact, "antisymmetry": antisymmetry,
        }
        if stop < period:
            result["additional_probes"] = broad_probes(c, 6189751 + t, audit, name)
        if lp:
            budget = c.height if lp["mode"] == "K" else c.budget
            objective = epsilon + as_mp(budget) / lp["X"]
            result["lp_primal_arb_agreement"] = audit.enclosure(objective, lp["primal_arb"], f"{name}.primal")
        results[name] = result
    return results


def zrat(value):
    return z3.RealVal(str(value))


def smt_majorization(c):
    t = z3.Real("t")
    solver = z3.SolverFor("QF_LRA")
    spline = 2 * (t - 1) - 3 * z3.If(t > 2, t - 2, 0) + z3.If(t > 4, t - 4, 0)
    target = z3.If(spline > 0, spline, 0)
    # Build these intervals directly from the individual floor definitions.
    endpoints = {Fraction(0), Fraction(c.period)}
    for m, _ in c.terms:
        endpoints.update(Fraction(c.period * j, m) for j in range(1, m))
    counts = {"unsat": 0, "sat": 0, "unknown": 0}
    witness = None
    ends = sorted(endpoints)
    for lo, hi in zip(ends, ends[1:]):
        midpoint = (lo + hi) / 2
        value = z3.Sum([zrat(coefficient) * int(m * midpoint // c.period) for m, coefficient in c.terms])
        solver.push()
        solver.add(t >= zrat(lo), t < zrat(hi), value < target)
        status = str(solver.check())
        counts[status] += 1
        if status != "unsat" and witness is None:
            witness = {
                "interval": [str(lo), str(hi)],
                "detail": str(solver.model()) if status == "sat" else solver.reason_unknown(),
            }
        solver.pop()
    return {"intervals": len(ends) - 1, "statuses": counts, "first_witness": witness}


def rational_dual_grid(period):
    # Integrate the floor rows on [1,L] with the positive measure dt/t^2.
    rates = range(1, period + 1)
    points = sorted(p * period for p in floor_breakpoints(rates, Fraction(1)) if p * period >= 1)
    weighted_rows = [(lo, hi, 1 / lo - 1 / hi) for lo, hi in zip(points, points[1:])]
    targets = sum(weight * max(g(lo), g(hi)) for lo, hi, weight in weighted_rows)
    coefficients = [
        sum(weight * (m * lo // period) for lo, _, weight in weighted_rows)
        for m in rates
    ]
    # Compute the same objective independently, integrating the individual
    # integer step indicators. The omitted [L,infinity) integral is nonnegative.
    moments = [sum(Fraction(m - j, period * j) for j in range(1, m)) for m in rates]
    return weighted_rows, targets, coefficients, moments


def smt_dual(period, mode, x, grid):
    rows, targets, coefficients, moments = grid
    # Right f(2) plus left f(L-2) equals K on the balanced subspace.
    weight = Fraction(1, x)
    balance_multiplier = -period * weight
    reduced_cost_violations = []
    for m, column, moment in zip(range(1, period + 1), coefficients, moments):
        at_two = (2 * m) // period
        at_reflection_left = (m * (period - 2) - 1) // period
        dual = zrat(column) + zrat(weight) * (at_two + at_reflection_left)
        dual += zrat(balance_multiplier) * zrat(Fraction(m, period))
        if mode == "B":
            # Add the rows u_m+c_m >= 0 with weight 1/X in the split budget.
            dual += zrat(weight)
        objective = moment if mode == "B" else moment - weight
        reduced_cost_violations.append(dual != zrat(objective))
    solver = z3.SolverFor("QF_LRA")
    solver.add(z3.Or(
        zrat(weight) < 0,
        *(zrat(w) < 0 for _, _, w in rows),
        *reduced_cost_violations,
    ))
    lower = as_mp(targets + weight * (g(2) + g(period - 2))) - mp.log(2)
    return {"negated_dual_feasibility": str(solver.check()), "columns": period,
            "integrated_rows": len(rows), "objective_lower_bound": decimal(lower)}


def check_smt(data, audit, certificates):
    names = ("chebyshev_2x_anchor", "A_T4", "A_T8", "A_T16", "B_T4")
    majorization = {}
    for name in names:
        result = smt_majorization(certificates[name])
        audit.require(result["statuses"]["unsat"] == result["intervals"], f"{name}.SMT", **result)
        majorization[name] = result
    dual = {}
    e2 = data["E2"]
    grids = {period: rational_dual_grid(period) for period in (30, 120)}
    anchor = smt_dual(30, "K", 8, grids[30])
    audit.require(anchor["negated_dual_feasibility"] == "unsat", "E2.anchor.SMT_dual", **anchor)
    dual["chebyshev_2x_anchor_K_X8"] = anchor
    for name, record in e2["saved_lp_certs"].items():
        period, mode, x = record["L"], record["mode"], record["X"]
        result = smt_dual(period, mode, x, grids[period])
        audit.require(result["negated_dual_feasibility"] == "unsat", f"{name}.SMT_dual", **result)
        saved = next(r for r in e2[f"L{period}_{mode}"] if r["X"] == x)
        audit.require(
            mp.mpf(result["objective_lower_bound"]) <= saved["certified_dual_lower_bound"],
            f"{name}.dual_lower_bound_order", **result,
        )
        dual[name] = result
    return {
        "logic": "QF_LRA", "majorization": majorization,
        "dual_method": "Independent exact dual witnesses for a truncated-integral relaxation. Oracle A supplied dual summaries without multipliers.",
        "dual_feasibility": dual,
    }


def check_zeros(data, audit, certificates):
    e3 = data["E3"]
    gp_zeros = gp("v=lfunzeros(lfuncreate(1),55); for(k=1,#v,print(v[k]));")
    audit.require(len(gp_zeros) >= 10, "E3.PARI_coverage", count=len(gp_zeros))
    reported = {r["index"]: r for r in e3["zeros_50"]}
    audit.require(set(reported) == set(range(1, 51)) and len(e3["zeros_50"]) == 50, "E3.A_coverage")
    x = int(e3["tightest_lp_X"])
    name = f"K_L120_X{x}"
    c = certificates[name]
    epsilon, height = c.epsilon(), as_mp(c.height)
    rows = []
    min_ratio = mp.inf
    for k in range(1, 51):
        rho = mp.zetazero(k)
        beta, gamma = rho.real, rho.imag
        m = abs(mellin_g(rho))
        bound = m ** 2 / 4
        ratio = epsilon ** beta * height ** (1 - beta) / (beta * m)
        min_ratio = min(min_ratio, ratio)
        audit.require(ratio > 1, f"E3.{k}.ratio", value=decimal(ratio))
        values = {
            "beta_arb": beta, "gamma_arb": gamma, "Mg_abs_arb": m,
            "eps_K_lb_arb": bound, "E_K_X_sqrt_lb_arb": m,
        }
        status = {
            field: audit.enclosure(
                value, reported[k][field], f"E3.{k}.{field}",
                strict_tolerance=None if field == "beta_arb" else "1e-50",
            )
            for field, value in values.items()
        }
        result = {"index": k, "gamma": decimal(gamma), "Mg_abs": decimal(m),
                  "eps_K_lower_bound": decimal(bound), "R": decimal(ratio), "arb_agreement": status}
        if k <= min(10, len(gp_zeros)):
            gp_gamma = gp_zeros[k - 1][0]
            difference = abs(mp.mpf(gp_gamma) - gamma)
            audit.require(difference < mp.mpf("1e-50"), f"E3.{k}.PARI_gamma", absolute_difference=decimal(difference))
            result["PARI_gamma"] = gp_gamma
            result["PARI_absolute_difference"] = decimal(difference)
        if k == 1:
            audit.enclosure(m, e3["rho1_Mg_abs_arb"], "E3.rho1_Mg_abs", strict_tolerance="1e-50")
            audit.enclosure(bound, e3["rho1_epsK_lb_arb"], "E3.rho1_epsK_lb", strict_tolerance="1e-50")
            saved_r1 = next(
                r["R_rho1_arb"] for r in e3["spectral_ratios"]
                if r["family"] == "lp_L120_K" and r["param"] == f"X={float(x)}"
            )
            squared_status = audit.enclosure(ratio ** 2, saved_r1, "E3.rho1_squared_ratio", strict_tolerance="1e-50")
        rows.append(result)
    # At beta=1/2, normalizing epsilon*K by its bound gives the square
    # of the frozen spec's R. Compare the stored minimum in that convention.
    reported_min = e3["min_R_across_50_lower"]
    discrepancy = audit.close(min_ratio ** 2, reported_min, "1e-11", "E3.A_min_squared_ratio")
    return {
        "certificate": name,
        "min_R": decimal(min_ratio),
        "oracle_a_ratio_normalization": "R squared on the critical line",
        "rho1_squared_ratio_arb_agreement": squared_status,
        "min_R_squared": decimal(min_ratio ** 2),
        "oracle_a_min_R_across_50_lower": reported_min,
        "squared_minimum_absolute_difference": discrepancy,
        "zeros": rows,
    }


def check_corollary(data, audit, certificates):
    source = r"""
spline(x) = max(0,min(2*(x-1),4-x));
verify(t, a, c, nn) = {
    my(den=1, integers, fac, minval, vp, prime_sum=0, powers=0, weighted=0, lgn=0, pp);
    for(i=1,#c,den=lcm(den,denominator(c[i])));
    integers=den*c;
    fac=vector(#a,i,floor(a[i]*nn)!);
    for(p=2,nn,if(isprime(p),
        vp=sum(i=1,#a,integers[i]*valuation(fac[i],p));
        if(p==2,minval=vp,minval=min(minval,vp));
        lgn+=vp*log(p);
        prime_sum+=spline(nn/p)*log(p);
        weighted+=(1-1/p)*spline(nn/p)*log(p);
        pp=p;
        while(pp<=nn,powers+=spline(nn/pp)*log(p);pp*=p);
    ));
    print(t,"|",nn,"|",den,"|",minval,"|",prime_sum/nn,"|",powers/nn,"|",lgn/(den*nn),"|",weighted/nn);
};
"""
    expected = {(t, n) for t in (8, 16, 32) for n in (200, 500, 1000)}
    for t, n in sorted(expected):
        c = certificates[f"A_T{t}"]
        rates = ",".join(str(Fraction(m, t)) for m, _ in c.terms)
        coefficients = ",".join(str(v) for _, v in c.terms)
        source += f"verify({t},[{rates}],[{coefficients}],{n});\n"
    saved = {(r["T"], r["n"]): r for r in data["E1"]["corollary4_checks"]}
    results = []
    for t_text, n_text, d_text, vp_text, *values in gp(source):
        t, n, d, vp = map(int, (t_text, n_text, d_text, vp_text))
        ref = saved[t, n]
        key = f"E1.corollary4.T{t}.n{n}"
        audit.require(d == ref["D"], f"{key}.D", value=d, reported=ref["D"])
        audit.require(vp >= 0 and vp == ref["min_vp_Nn"], f"{key}.min_vp", value=vp, reported=ref["min_vp_Nn"])
        fields = ("prime_sum_p", "prime_sum_prime_powers", "log_Nn_over_Dn", "dwork_weighted_prime_sum")
        comparisons = {
            field: {"value": value, "absolute_difference": audit.close(mp.mpf(value), ref[field], "1e-11", f"{key}.{field}")}
            for field, value in zip(fields, values, strict=True)
        }
        prime, prime_power, log_n, _ = map(mp.mpf, values)
        audit.require(prime <= prime_power <= log_n, f"{key}.prime_sum_chain")
        results.append({"T": t, "n": n, "D": d, "min_vp_Nn": vp, **comparisons})
    audit.require({(r["T"], r["n"]) for r in results} == set(saved) == expected and len(results) == 9, "E1.corollary4.coverage")
    return results


def check_controls(data, audit):
    e4 = data["E4"]
    results = {}
    for b in (4, 8):
        saved = e4["compact_generator_controls"][f"b={b}"]
        beta = Fraction(b.bit_length() - 1, 4)
        rho = mp.mpc(mp.log(b), mp.pi) / mp.log(16)
        residual = abs(1 + b * 16 ** (-rho))
        audit.require(residual < mp.mpf("1e-75"), f"E4.b{b}.zero", absolute_residual=decimal(residual))
        mg = abs(mellin_g(rho))
        lb_coeff = mg * (rho.real / (1 - rho.real)) ** (1 - rho.real)
        for key, value in (("beta", rho.real), ("theoretical_exponent", as_mp(beta - 1)),
                           ("mellin_zero_residual_upper", residual), ("Mg_abs", mg), ("var_lb_coeff", lb_coeff)):
            audit.close(value, saved[key], "1e-12", f"E4.b{b}.{key}")
        references = {r["n"]: r for r in saved["rows"]}
        audit.require(set(references) == set(ODD_N), f"E4.b{b}.coverage")
        rows = []
        scaling = []
        for n in ODD_N:
            coefficients = [(-b) ** j for j in range(n)]
            dilations = [0] * (n + 1)
            for j, coefficient in enumerate(coefficients):
                dilations[j] += coefficient
                dilations[j + 1] += b * coefficient
            telescopes = dilations == [1, *([0] * (n - 1)), b ** n]
            audit.require(telescopes, f"E4.b{b}.n{n}.telescoping", coefficients=dilations)
            # The two surviving spline supports are disjoint, and the defect
            # integrates to b^n / 16^n times the integral of the original spline.
            eps_weight = Fraction(dilations[-1], 16 ** n)
            eps = as_mp(eps_weight) * mp.log(2)
            height, budget = 2 * dilations[-1], sum(map(abs, coefficients))
            x = height / eps
            objective = eps + height / x
            lower = lb_coeff * x ** (rho.real - 1)
            ratio = eps ** rho.real * height ** (1 - rho.real) / (rho.real * mg)
            audit.require(objective >= lower and ratio > 1, f"E4.b{b}.n{n}.theorem1")
            ref = references[n]
            for key, value in (("K", height), ("B", budget)):
                audit.require(value == ref[key], f"E4.b{b}.n{n}.{key}", value=value, reported=ref[key])
            metrics = {"eps": eps, "E_K_at_X": objective, "E_K_lower_bound": lower,
                       "spectral_ratio_lower": ratio, "log_E_over_log_X": mp.log(objective) / mp.log(x)}
            for key, value in metrics.items():
                audit.close(value, ref[key], "1e-12", f"E4.b{b}.n{n}.{key}")
            rows.append({"n": n, "telescoping": telescopes, "K": height, "B": budget,
                         "X_balanced": decimal(x), **{key: decimal(value) for key, value in metrics.items()}})
            scaling.append((Fraction(height) / eps_weight, 2 * eps_weight, x, objective))
        x_first, e_first, x1, e1 = scaling[0]
        x_last, e_last, xn, en = scaling[-1]
        exact_exponent = beta - 1
        audit.require(
            (e_last / e_first) ** exact_exponent.denominator == (x_last / x_first) ** exact_exponent.numerator,
            f"E4.b{b}.exact_log_log_slope",
        )
        measured = mp.log(en / e1) / mp.log(xn / x1)
        audit.close(measured, saved["measured_slope"], "1e-12", f"E4.b{b}.measured_slope")
        results[f"b={b}"] = {"rho": decimal(rho), "zero_residual": decimal(residual), "Mg_abs": decimal(mg),
                             "lb_coefficient": decimal(lb_coeff), "exact_slope": str(exact_exponent),
                             "measured_slope": decimal(measured), "rows": rows}

    saved = e4["floor_subspace_N8_L16"]
    mg = mellin_g(mp.mpf(3) / 4)
    coefficient = mg * mp.root(3, 4)
    audit.close(mg, saved["Mg_at_3_4"], "1e-12", "E4.N8.Mg_at_3_4")
    audit.close(coefficient, saved["lb_coeff_3_4"], "1e-12", "E4.N8.lb_coeff_3_4")
    variables = [z3.Real(f"c_{m}") for m in range(1, 17)]
    solver = z3.SolverFor("QF_LRA")
    solver.add(z3.Sum([m * c for m, c in enumerate(variables, 1)]) == 0)
    for t, rhs in ((2, 2), (32, 0)):
        solver.add(z3.Sum([c * (m * t // 16 - 8 * (m * t // 256)) for m, c in enumerate(variables, 1)]) >= rhs)
    status = str(solver.check())
    audit.require(status == "unsat", "E4.N8.SMT", status=status)
    audit.require(
        {r["X"] for r in saved["rows"]} == {8, 16, 32, 64, 128, 256, 512, 1024, 2048}
        and all(r["status"] == "Infeasible" for r in saved["rows"]),
        "E4.N8.A_status",
    )
    results["N8"] = {"Mg_at_3_4": decimal(mg), "lb_coeff_3_4": decimal(coefficient),
                     "logic": "QF_LRA", "variables": 16, "status": status}
    return results


def main():
    raw = (ARTIFACTS / "oracle_a_results.json").read_bytes()
    data = json.loads(raw)
    audit = Audit()
    certificates = {}
    checks = (
        ("1_mobius_variation", check_variation, ()),
        ("2_saved_certificates", check_certificates, (certificates,)),
        ("3_smt", check_smt, (certificates,)),
        ("4_riemann_zeros", check_zeros, (certificates,)),
        ("5_corollary4", check_corollary, (certificates,)),
        ("6_planted_zero_controls", check_controls, ()),
    )
    results = {}
    for name, check, args in checks:
        before = len(audit.disagreements)
        try:
            result = check(data, audit, *args)
        except Exception as error:
            print_exc()
            audit.require(False, name, exception=type(error).__name__, detail=str(error))
            result = None
        passed = len(audit.disagreements) == before
        results[name] = {"passed": passed, "results": result}
        print(f"{name} {'PASS' if passed else 'FAIL'}", flush=True)

    report = {
        "oracle": "B", "mpmath_dps": mp.dps, "oracle_a_sha256": sha256(raw).hexdigest(),
        "checks": results, "all_checks_passed": not audit.disagreements,
        "disagreements_count": len(audit.disagreements), "disagreements": audit.disagreements,
    }
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=HERE, delete=False) as file:
        temporary = Path(file.name)
        try:
            json.dump(report, file, indent=2, allow_nan=False)
            file.write("\n")
            file.close()
            temporary.replace(ARTIFACTS / "oracle_b_verification.json")
        finally:
            temporary.unlink(missing_ok=True)
    print(f"all_checks_passed={str(report['all_checks_passed']).lower()} disagreements_count={len(audit.disagreements)}")
    return int(bool(audit.disagreements))


if __name__ == "__main__":
    sys.exit(main())
