#!/usr/bin/env python3
"""Generate publication-grade vector (PDF) and raster (PNG, 300 DPI) figures
directly from verified Oracle A + FormalGen JSON artifacts.

Every plotted series is derived deterministically from:
  - artifacts/oracle_a_results.json
  - artifacts/formalgen_suite_results.json
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS = ROOT / "artifacts"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic styling (Okabe-Ito colorblind-safe palette)
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Computer Modern Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "grid.linewidth": 0.5,
    "figure.dpi": 150,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

C_BLUE = "#0072B2"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_ORANGE = "#E69F00"
C_SKY = "#56B4E9"
C_DARK = "#222222"


def save_fig(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    plt.close(fig)


def make_fig1(oa: dict) -> None:
    e1 = oa["E1"]
    e2 = oa["E2"]
    e3 = oa["E3"]

    Xs = np.array(e2["X_grid"], dtype=float)
    mg1 = e3["rho1_Mg_abs_arb"]["mid"]
    lb_curve = mg1 * (Xs ** -0.5)

    lp120_K = np.array([r["primal_arb"]["mid"] for r in e2["L120_K"]], dtype=float)
    lp120_K_dual = np.array([r["certified_dual_lower_bound"] for r in e2["L120_K"]], dtype=float)
    lp60_K = np.array([r["primal_arb"]["mid"] for r in e2["L60_K"]], dtype=float)
    lp120_B = np.array([r["primal_arb"]["mid"] for r in e2["L120_B"]], dtype=float)
    lp120_B_dual = np.array([r["certified_dual_lower_bound"] for r in e2["L120_B"]], dtype=float)
    lp60_B = np.array([r["primal_arb"]["mid"] for r in e2["L60_B"]], dtype=float)

    # Constructive upper envelopes across all Variant A and Variant B certificates
    va = e1["variant_a"]
    vb = e1["variant_b"]
    env_a_K = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["K_float"] / x for r in va) for x in Xs])
    env_b_K = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["K_float"] / x for r in vb) for x in Xs])
    env_a_B = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["B_float"] / x for r in va) for x in Xs])
    env_b_B = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["B_float"] / x for r in vb) for x in Xs])

    cheb = e2["chebyshev_2x_anchor"]["verification"]
    cheb_K = cheb["epsilon_arb"]["mid"] + cheb["K_float"] / Xs
    cheb_B = cheb["epsilon_arb"]["mid"] + cheb["B_float"] / Xs

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85), sharey=True)

    # Panel A: E_K(X)
    ax1.loglog(Xs, cheb_K, color="#888888", ls=":", lw=1.3, label=r"$2\times$ Chebyshev ($L=30, K=2$)")
    ax1.loglog(Xs, env_b_K, color=C_ORANGE, ls="-.", lw=1.4, label=r"Variant B envelope ($T\leq 256$)")
    ax1.loglog(Xs, env_a_K, color=C_VERM, ls="-", lw=1.6, marker="s", ms=3.2, markevery=2, label=r"Variant A envelope ($T\leq 512$)")
    ax1.loglog(Xs, lp60_K, color=C_SKY, ls="--", lw=1.3, label=r"Grid LP ($L=60$)")
    ax1.loglog(Xs, lp120_K, color=C_BLUE, ls="-", lw=1.8, marker="o", ms=3.5, markevery=2, label=r"Grid LP ($L=120$, primal & Arb dual)")
    ax1.loglog(Xs, lp120_K_dual, color=C_BLUE, ls=":", lw=0.9, alpha=0.8)
    ax1.loglog(Xs, lb_curve, color=C_DARK, ls="--", lw=1.6, label=r"Thm 1: $|\mathcal{M}g(\rho_1)|\,X^{-1/2}$")
    ax1.fill_between(Xs, lb_curve * 0.45, lb_curve, color=C_DARK, alpha=0.07)
    ax1.set_title(r"(a) Intrinsic-Height Frontier $\mathcal{E}_K(X)$")
    ax1.set_xlabel(r"Scale parameter $X$")
    ax1.set_ylabel(r"Variational cost $\epsilon(c) + \{K,B\}(c)/X$")
    ax1.set_xlim(Xs[0] * 0.9, Xs[-1] * 1.1)
    y_top = max(float(cheb_B.max()), float(env_b_B.max()), float(env_a_B.max())) * 1.45
    ax1.set_ylim(lb_curve[-1] * 0.55, y_top)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel B: E_B(X)
    ax2.loglog(Xs, cheb_B, color="#888888", ls=":", lw=1.3, label=r"$2\times$ Chebyshev ($L=30, B=10$)")
    ax2.loglog(Xs, env_b_B, color=C_ORANGE, ls="-.", lw=1.4, label=r"Variant B envelope ($T\leq 256$)")
    ax2.loglog(Xs, env_a_B, color=C_VERM, ls="-", lw=1.6, marker="s", ms=3.2, markevery=2, label=r"Variant A envelope ($T\leq 512$)")
    ax2.loglog(Xs, lp60_B, color=C_SKY, ls="--", lw=1.3, label=r"Grid LP ($L=60$)")
    ax2.loglog(Xs, lp120_B, color=C_BLUE, ls="-", lw=1.8, marker="o", ms=3.5, markevery=2, label=r"Grid LP ($L=120$, primal & Arb dual)")
    ax2.loglog(Xs, lp120_B_dual, color=C_BLUE, ls=":", lw=0.9, alpha=0.8)
    ax2.loglog(Xs, lb_curve, color=C_DARK, ls="--", lw=1.6, label=r"Thm 1: $|\mathcal{M}g(\rho_1)|\,X^{-1/2}$")
    ax2.fill_between(Xs, lb_curve * 0.45, lb_curve, color=C_DARK, alpha=0.07)
    # Note max duality gap on L=120 E_B (outward rounded)
    max_gap = max(r["duality_gap_upper"] for r in e2["L120_B"])
    exp_g = int(math.floor(math.log10(max_gap)))
    mant_g = math.ceil((max_gap / (10 ** exp_g)) * 10.0) / 10.0
    ax2.text(
        0.96, 0.95,
        rf"Max Arb primal–dual gap" + "\n" + rf"($L=120$): $\leq {mant_g:.1f}\times 10^{{{exp_g}}}$",
        transform=ax2.transAxes, fontsize=7.8, va="top", ha="right",
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", alpha=0.95),
    )
    ax2.set_title(r"(b) $\ell^1$-Budget Frontier $\mathcal{E}_B(X)$")
    ax2.set_xlabel(r"Scale parameter $X$")
    ax2.set_xlim(Xs[0] * 0.9, Xs[-1] * 1.1)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    save_fig(fig, "fig1_variational_frontier")


def make_fig2(oa: dict, fg: dict) -> None:
    va = oa["E1"]["variant_a"]
    vb = oa["E1"]["variant_b"]

    Ta = np.array([r["T"] for r in va], dtype=float)
    Tb = np.array([r["T"] for r in vb], dtype=float)

    # Theoretical normalized coefficients T * eps_bound / V
    th_a = np.array([r["T"] * r["eps_upper_bound"] / r["V_float"] for r in va], dtype=float)
    emp_a = np.array([r["T_eps_over_V"] for r in va], dtype=float)

    th_b = np.array([r["T"] * r["eps_bound_exact"] / r["V_float"] for r in vb], dtype=float)
    emp_b = np.array([r["T_eps_over_V"] for r in vb], dtype=float)

    Ba = np.array([r["B_over_V"] for r in va], dtype=float)
    Ka = np.array([r["K_over_V"] for r in va], dtype=float)
    Bb = np.array([r["B_over_V"] for r in vb], dtype=float)
    Kb = np.array([r["K_over_V"] for r in vb], dtype=float)

    crossover_T = fg["z3_connection_screen"]["theoretical_bound_crossover"]["crossover_T_at_Q_half_V"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85))

    # Panel A: Normalized excess T*eps/V (Theoretical vs Empirical)
    ax1.semilogx(Ta, th_a, color=C_BLUE, ls="--", lw=1.5, label=r"Var A bound: $H_{T-1} + Q/V$")
    ax1.semilogx(Tb, th_b, color=C_VERM, ls="--", lw=1.5, label=r"Var B bound (log-free, Thm 2B)")
    ax1.semilogx(Tb, emp_b, color=C_VERM, ls="-", lw=1.8, marker="^", ms=4.2, label=r"Var B actual $T\epsilon/V$")
    ax1.semilogx(Ta, emp_a, color=C_BLUE, ls="-", lw=1.8, marker="o", ms=4.2, label=r"Var A actual $T\epsilon/V$ (empirical)")
    ax1.axvline(crossover_T, color="#555555", ls=":", lw=1.15)
    ax1.annotate(
        f"Worst-case bound\ncrossover ($T={crossover_T}$)",
        xy=(crossover_T, 4.02),
        xytext=(crossover_T * 1.65, 2.02),
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9),
        fontsize=7.6, color="#222222",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.94),
    )
    ax1.set_title(r"(a) Worst-Case Bound vs. Empirical $T\epsilon(c_T)/V(T)$")
    ax1.set_xlabel(r"Truncation horizon $T$")
    ax1.set_ylabel(r"Normalized excess $T\epsilon(c_T)/V(T)$")
    ax1.set_ylim(0.4, 7.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel B: Height K/V and Budget B/V vs proved ceilings
    ax2.semilogx(Tb, Bb, color=C_VERM, ls="-", lw=1.7, marker="^", ms=4.0, label=r"Var B $B/V$ (ceiling $10$)")
    ax2.semilogx(Tb, Kb, color=C_ORANGE, ls="-", lw=1.7, marker="v", ms=4.0, label=r"Var B $K/V$ (ceiling $5$)")
    ax2.semilogx(Ta, Ba, color=C_BLUE, ls="-", lw=1.7, marker="s", ms=3.8, label=r"Var A $B/V$ (ceiling $2$)")
    ax2.semilogx(Ta, Ka, color=C_GREEN, ls="-", lw=1.7, marker="o", ms=3.8, label=r"Var A $K/V = Q/V$ (ceiling $1$)")
    for y_ceil, col in [(10, C_VERM), (5, C_ORANGE), (2, C_BLUE), (1, C_GREEN)]:
        ax2.axhline(y_ceil, color=col, ls=":", lw=0.9, alpha=0.65)
    ax2.set_title(r"(b) Cost Ratios $K/V$ and $B/V$ vs. Proved Ceilings")
    ax2.set_xlabel(r"Truncation horizon $T$")
    ax2.set_ylabel(r"Ratio to variation $V(T)$")
    ax2.set_ylim(0.0, 10.9)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    save_fig(fig, "fig2_formalgen_crossover")


def make_fig3(oa: dict) -> None:
    e3 = oa["E3"]
    e4 = oa["E4"]["compact_generator_controls"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85))

    # Panel A: E4a exact exponent shift (-1/2 -> -1/4)
    for key, col, mk, lbl_b in [
        ("b=4", C_BLUE, "o", r"$b=4,\ \beta=1/2$ (slope $-0.500$)"),
        ("b=8", C_VERM, "s", r"$b=8,\ \beta=3/4$ (slope $-0.250$)"),
    ]:
        blk = e4[key]
        xs = np.array([r["X_balanced"] for r in blk["rows"]], dtype=float)
        es = np.array([r["E_K_at_X"] for r in blk["rows"]], dtype=float)
        lbs = np.array([r["E_K_lower_bound"] for r in blk["rows"]], dtype=float)
        ax1.loglog(xs, es, color=col, ls="-", lw=1.8, marker=mk, ms=4.5, label=lbl_b)
        ax1.loglog(xs, lbs, color=col, ls="--", lw=1.2, alpha=0.8, label=rf"Thm 1 lower ($b={blk['b']}$)")

    ax1.set_title(r"(a) Planted Zero Controls: Exact $-1/2 \to -1/4$ Shift")
    ax1.set_xlabel(r"Balanced scale $\hat{X}_n = K_n / \epsilon_n$")
    ax1.set_ylabel(r"Constructed cost $J_n = \epsilon_n + K_n/\hat{X}_n$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel B: E3 spectral ratios R_{rho_k} across first 50 Riemann zeros
    zeros = e3["zeros_50"]
    tight_X = e3["tightest_lp_X"]
    tight_row = next(r for r in oa["E2"]["L120_K"] if r["X"] == tight_X)
    tight_prod = tight_row["verification"]["epsilon_arb"]["mid"] * tight_row["verification"]["K_float"]

    ks = np.array([z["index"] for z in zeros], dtype=int)
    gammas = np.array([z["gamma_arb"]["mid"] for z in zeros], dtype=float)
    ratios = np.array([tight_prod / z["eps_K_lb_arb"]["mid"] for z in zeros], dtype=float)

    ax2.semilogy(gammas, ratios, color=C_BLUE, marker="o", ms=3.5, lw=1.1, label=rf"$R_{{\rho_k}}(c^*)$ on LP ($L=120, X={int(tight_X)}$)")
    ax2.axhline(1.0, color=C_VERM, ls="--", lw=1.4, label=r"Theorem 1 spectral barrier ($R_{\rho}=1$)")
    ax2.fill_between([gammas[0] - 2, gammas[-1] + 2], 0.2, 1.0, color=C_VERM, alpha=0.08)
    ax2.annotate(
        rf"$\rho_1\ (\gamma_1\approx 14.13)$" + f"\n$R_{{\\rho_1}} \\approx {ratios[0]:.1f}$",
        xy=(gammas[0], ratios[0]),
        xytext=(gammas[0] + 24, ratios[0] * 1.4),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9),
        fontsize=7.8,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.92),
    )
    ax2.set_title(r"(b) Spectral Margin Across First 50 Riemann Zeros $\rho_1,\dots,\rho_{50}$")
    ax2.set_xlabel(r"Zero height $\gamma_k = \mathrm{Im}\,\rho_k$")
    ax2.set_ylabel(r"Spectral ratio $R_{\rho_k}(c^*) = 4\epsilon K / |\mathcal{M}g(\rho_k)|^2$")
    ax2.set_xlim(gammas[0] - 3, gammas[-1] + 3)
    ax2.set_ylim(0.5, ratios.max() * 2.5)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    save_fig(fig, "fig3_spectral_ratios_and_planted_control")


def make_fig4(fg: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.0), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel A: FormalGen StaticFamily compositional crossover diagram
    ax1.set_xlim(-0.1, 10.3)
    ax1.set_ylim(0, 7.2)
    ax1.axis("off")
    ax1.set_title("(a) FormalGen Typed Crossover & Lean v4.12.0 Certificates", pad=6)

    def draw_box(x, y, w, h, text, fc, ec, fontsize=6.5):
        box = patches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.12,rounding_size=0.15",
            facecolor=fc, edgecolor=ec, linewidth=1.2,
        )
        ax1.add_patch(box)
        ax1.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=fontsize, color="#111111")

    # Shared prefix
    draw_box(0.1, 5.5, 4.3, 1.2, "Shared Prefix (O1–O4)\nMöbius variation → signed round\n→ balance atom ($K=Q, B\\leq 2V$)", "#EEF5FB", C_BLUE)
    # Parent A branch
    draw_box(0.1, 3.2, 4.3, 1.45, "Parent A: Single-Period (Thm 2A)\n$f_{\\mathrm{periodicity}}$ ($L=T$)\n$\\epsilon \\leq (H_{T-1}V+Q)/T$\n90 Lean decls audited (PASS)", "#E8F6F0", C_GREEN)
    # Donor
    draw_box(5.6, 5.5, 4.5, 1.2, "Carry-Repair Donor (Thm 2B)\n$f_{\\mathrm{carry\\_repair}}$ ($q=2T, L=2T^2$)\nContract bounds: $K\\leq 5V, B\\leq 10V$\n40 Lean decls audited (PASS)", "#FFF4E5", C_ORANGE)
    # Child B branch
    draw_box(5.6, 3.2, 4.5, 1.45, "Child B: Typed Crossover Graft\nSubstitute $f_{\\mathrm{periodicity}}$ with\n$[f_{\\mathrm{enter}}, f_{\\mathrm{carry\\_repair}}, f_{\\mathrm{exit}}]$\n115 Lean decls audited (PASS)", "#FDEEE7", C_VERM)
    # Shared suffix
    draw_box(0.9, 0.65, 8.4, 1.4, "Shared Suffix (O5–O6): Contract Upper-Bound Envelope\n$f_{\\mathrm{variational\\_cost}}$: $E_K^{\\mathrm{ub}} = \\epsilon_{\\mathrm{ub}} + K/X \\leq E_B^{\\mathrm{ub}} = \\epsilon_{\\mathrm{ub}} + B/X$\nStaticFamily functoriality + axioms $\\subseteq \\{\\mathrm{propext},\\mathrm{choice},\\mathrm{Quot}\\}$", "#F4EFFA", C_PURPLE)

    arrow_kw = dict(arrowstyle="-|>", lw=1.3, color="#333333", mutation_scale=11)
    ax1.annotate("", xy=(2.25, 4.78), xytext=(2.25, 5.42), arrowprops=arrow_kw)
    ax1.annotate("", xy=(7.85, 4.78), xytext=(7.85, 5.42), arrowprops=dict(arrowstyle="-|>", lw=1.3, color=C_ORANGE, mutation_scale=11))
    ax1.annotate("", xy=(5.46, 3.92), xytext=(4.54, 3.92), arrowprops=dict(arrowstyle="-|>", lw=1.3, ls="--", color=C_VERM, mutation_scale=11))
    ax1.text(5.0, 4.18, "edit", ha="center", fontsize=7.2, color=C_VERM, fontweight="bold")
    ax1.annotate("", xy=(3.4, 2.18), xytext=(2.25, 3.08), arrowprops=arrow_kw)
    ax1.annotate("", xy=(6.7, 2.18), xytext=(7.85, 3.08), arrowprops=arrow_kw)

    # Panel B: 12-fault mutation benchmark table/bar
    mb = fg["mutation_benchmark"]
    faults = mb["faults"]
    labels = [
        "F01 Wrong rounding sign",
        "F02 Missing balance atom",
        "F03 Wrong claimed period",
        "F04 Missing carry branch",
        "F05 Insufficient carry wt",
        "F06 Endpoint-only trap",
        "F07 Bad denom. clearance",
        "F08 Missing $p^j$ ($j\\geq 2$)",
        "F09 Reversed Jensen sign",
        "F10 Wrong Mellin exp.",
        "F11 Interior Mellin zero",
        "F12 FormalGen contract",
    ]
    caught = [1 if f["caught"] else 0 for f in faults]
    mech = [
        "Left-limit sweep",
        "Exact balance",
        "Grid check",
        "Left-limit sweep",
        "Left-limit sweep",
        "Left-limit (naive miss!)",
        "LCM integrality",
        "Legendre $v_p$",
        "Jensen sign",
        "Z3 UNSAT",
        "Mellin zero test",
        "Z3 UNSAT",
    ]

    ys = np.arange(len(labels))[::-1]
    colors = [C_GREEN if c else C_VERM for c in caught]
    ax2.barh(ys, [1.0] * len(labels), color=colors, alpha=0.82, height=0.68, edgecolor="#222222", lw=0.6)
    ax2.set_yticks(ys)
    ax2.set_yticklabels(labels, fontsize=7.8)
    ax2.set_xlim(0, 1.55)
    ax2.set_xticks([])
    ax2.grid(False)
    for y_pos, c_flag, m_txt in zip(ys, caught, mech):
        tag = "CAUGHT" if c_flag else "MISSED"
        ax2.text(0.5, y_pos, tag, ha="center", va="center", color="white", fontweight="bold", fontsize=7.4)
        ax2.text(1.04, y_pos, m_txt, ha="left", va="center", color="#222222", fontsize=7.2)
    ax2.set_title(f"(b) 12-Fault Mutation Benchmark ({mb['caught_faults']}/{mb['total_faults']} Caught)", pad=6)
    for spine in ("top", "right", "bottom"):
        ax2.spines[spine].set_visible(False)

    fig.tight_layout()
    save_fig(fig, "fig4_formalgen_architecture_and_mutations")


def main() -> None:
    oa = json.loads((ARTIFACTS / "oracle_a_results.json").read_text(encoding="utf-8"))
    fg = json.loads((ARTIFACTS / "formalgen_suite_results.json").read_text(encoding="utf-8"))
    make_fig1(oa)
    make_fig2(oa, fg)
    make_fig3(oa)
    make_fig4(fg)
    print(f"FIGURES_DONE dir={FIG_DIR}")


if __name__ == "__main__":
    main()
