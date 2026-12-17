#!/usr/bin/env python3
"""Generate publication-grade vector (PDF) and raster (PNG, 300 DPI) figures
directly from verified Oracle A + FormalGen JSON artifacts.

Every plotted series is derived deterministically from:
  - artifacts/oracle_a_results.json
  - artifacts/formalgen_suite_results.json

Figures are rendered at the exact manuscript text width (6.50 in on US Letter
with 1.0 in margins) in pure sans-serif (Liberation Sans / DejaVu Sans) with
8.5 pt base label/tick/legend typography (standard Matplotlib mathtext script
scaling) and zero Type 3, STIX, or serif embedded fonts.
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

WIDTH = 6.50  # exact manuscript text width (US Letter 8.5 in - 2 * 1.0 in margins)

# Clean Rule 18 academic styling (pure sans-serif + Okabe-Ito colorblind-safe palette)
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "DejaVu Sans",
    "mathtext.it": "DejaVu Sans:italic",
    "mathtext.bf": "DejaVu Sans:bold",
    "mathtext.sf": "DejaVu Sans",
    "mathtext.cal": "DejaVu Sans:italic",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.titlepad": 5.0,
    "axes.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.7,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "grid.linewidth": 0.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "svg.fonttype": "none",
})

C_BLUE = "#0072B2"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_ORANGE = "#E69F00"
C_SKY = "#56B4E9"
C_DARK = "#111111"


def save_fig(fig: plt.Figure, stem: str) -> None:
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    fig.savefig(png_path, dpi=300)
    plt.close(fig)
    print(f"Generated {pdf_path.relative_to(ROOT)} and {png_path.relative_to(ROOT)}")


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

    va = e1["variant_a"]
    vb = e1["variant_b"]
    env_a_K = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["K_float"] / x for r in va) for x in Xs])
    env_b_K = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["K_float"] / x for r in vb) for x in Xs])
    env_a_B = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["B_float"] / x for r in va) for x in Xs])
    env_b_B = np.array([min(r["verification"]["epsilon_arb"]["mid"] + r["verification"]["B_float"] / x for r in vb) for x in Xs])

    cheb = e2["chebyshev_2x_anchor"]["verification"]
    cheb_K = cheb["epsilon_arb"]["mid"] + cheb["K_float"] / Xs
    cheb_B = cheb["epsilon_arb"]["mid"] + cheb["B_float"] / Xs

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(WIDTH, 3.65), sharey=True)
    fig.subplots_adjust(left=0.105, right=0.985, bottom=0.14, top=0.73, wspace=0.08)

    y_top = max(float(cheb_B.max()), float(env_b_B.max()), float(env_a_B.max())) * 1.45
    y_bot = lb_curve[-1] * 0.55

    # Panel (a): E_K(X)
    l1, = ax1.loglog(Xs, cheb_K, color="#777777", ls=":", lw=1.3, label=r"$2\times$ Chebyshev ($L=30$)")
    l2, = ax1.loglog(Xs, env_b_K, color=C_ORANGE, ls="-.", lw=1.4, label=r"Variant B ($T\leq 256$)")
    l3, = ax1.loglog(Xs, env_a_K, color=C_VERM, ls="-", lw=1.5, marker="s", ms=3.0, markevery=2, label=r"Variant A ($T\leq 512$)")
    l4, = ax1.loglog(Xs, lp60_K, color=C_SKY, ls="--", lw=1.3, label=r"Grid LP ($L=60$)")
    l5, = ax1.loglog(Xs, lp120_K, color=C_BLUE, ls="-", lw=1.7, marker="o", ms=3.2, markevery=2, label=r"Grid LP ($L=120$, primal & dual)")
    ax1.loglog(Xs, lp120_K_dual, color=C_BLUE, ls=":", lw=0.9, alpha=0.8)
    l6, = ax1.loglog(Xs, lb_curve, color=C_DARK, ls="--", lw=1.5, label=r"Thm 1: $|\mathcal{M}g(\rho_1)|X^{-1/2}$")
    ax1.fill_between(Xs, lb_curve * 0.45, lb_curve, color=C_DARK, alpha=0.07)
    ax1.set_title(r"(a) Intrinsic-height frontier $\mathcal{E}_K(X)$")
    ax1.set_xlabel(r"Scale parameter $X$")
    ax1.set_ylabel(r"Variational cost $\epsilon(c) + \{K,B\}(c)/X$")
    ax1.set_xlim(Xs[0] * 0.85, Xs[-1] * 1.15)
    ax1.set_ylim(y_bot, y_top)

    # Panel (b): E_B(X)
    ax2.loglog(Xs, cheb_B, color="#777777", ls=":", lw=1.3)
    ax2.loglog(Xs, env_b_B, color=C_ORANGE, ls="-.", lw=1.4)
    ax2.loglog(Xs, env_a_B, color=C_VERM, ls="-", lw=1.5, marker="s", ms=3.0, markevery=2)
    ax2.loglog(Xs, lp60_B, color=C_SKY, ls="--", lw=1.3)
    ax2.loglog(Xs, lp120_B, color=C_BLUE, ls="-", lw=1.7, marker="o", ms=3.2, markevery=2)
    ax2.loglog(Xs, lp120_B_dual, color=C_BLUE, ls=":", lw=0.9, alpha=0.8)
    ax2.loglog(Xs, lb_curve, color=C_DARK, ls="--", lw=1.5)
    ax2.fill_between(Xs, lb_curve * 0.45, lb_curve, color=C_DARK, alpha=0.07)

    max_gap = max(r["duality_gap_upper"] for r in e2["L120_B"])
    exp_g = int(math.floor(math.log10(max_gap)))
    mant_g = math.ceil((max_gap / (10 ** exp_g)) * 10.0) / 10.0
    ax2.text(
        0.97, 0.96,
        f"Max Arb duality gap\n(L = 120): " + rf"$\leq {mant_g:.1f}\times 10^{{{exp_g}}}$",
        transform=ax2.transAxes, fontsize=8.5, va="top", ha="right",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.95),
    )
    ax2.set_title(r"(b) $\ell^1$-budget frontier $\mathcal{E}_B(X)$")
    ax2.set_xlabel(r"Scale parameter $X$")
    ax2.set_xlim(Xs[0] * 0.85, Xs[-1] * 1.15)

    fig.legend(
        handles=[l1, l2, l3, l4, l5, l6],
        loc="upper center", bbox_to_anchor=(0.54, 0.99),
        ncol=3, frameon=False, fontsize=8.5, handlelength=2.0, columnspacing=1.1, handletextpad=0.45,
    )
    save_fig(fig, "fig1_variational_frontier")


def make_fig2(oa: dict, fg: dict) -> None:
    va = oa["E1"]["variant_a"]
    vb = oa["E1"]["variant_b"]

    Ta = np.array([r["T"] for r in va], dtype=float)
    Tb = np.array([r["T"] for r in vb], dtype=float)

    th_a = np.array([r["T"] * r["eps_upper_bound"] / r["V_float"] for r in va], dtype=float)
    emp_a = np.array([r["T_eps_over_V"] for r in va], dtype=float)
    th_b = np.array([r["T"] * r["eps_bound_exact"] / r["V_float"] for r in vb], dtype=float)
    emp_b = np.array([r["T_eps_over_V"] for r in vb], dtype=float)

    Ba = np.array([r["B_over_V"] for r in va], dtype=float)
    Ka = np.array([r["K_over_V"] for r in va], dtype=float)
    Bb = np.array([r["B_over_V"] for r in vb], dtype=float)
    Kb = np.array([r["K_over_V"] for r in vb], dtype=float)

    crossover_T = fg["z3_connection_screen"]["theoretical_bound_crossover"]["crossover_T_at_Q_half_V"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(WIDTH, 3.60))
    fig.subplots_adjust(left=0.09, right=0.985, bottom=0.145, top=0.88, wspace=0.26)

    # Panel (a): Normalized excess
    ax1.semilogx(Ta, th_a, color=C_BLUE, ls="--", lw=1.4, label=r"Var A bound ($H_{T-1}+Q/V$)")
    ax1.semilogx(Tb, th_b, color=C_VERM, ls="--", lw=1.4, label=r"Var B bound (Thm 2B)")
    ax1.semilogx(Tb, emp_b, color=C_VERM, ls="-", lw=1.6, marker="^", ms=4.0, label=r"Var B actual $T\epsilon/V$")
    ax1.semilogx(Ta, emp_a, color=C_BLUE, ls="-", lw=1.6, marker="o", ms=4.0, label=r"Var A actual $T\epsilon/V$")
    ax1.plot([crossover_T, crossover_T], [0.3, 6.2], color="#555555", ls=":", lw=1.1)
    ax1.annotate(
        f"Bound crossover\n(T = {crossover_T})",
        xy=(crossover_T, 4.02),
        xytext=(crossover_T * 2.1, 1.95),
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9),
        fontsize=8.5, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#cccccc", alpha=0.95),
    )
    ax1.set_title(r"(a) Bounds vs. actual $T\epsilon/V$")
    ax1.set_xlabel(r"Truncation horizon $T$")
    ax1.set_ylabel(r"Normalized excess $T\epsilon(c_T)/V(T)$")
    ax1.set_ylim(0.3, 8.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="none", fontsize=8.5, handlelength=1.8, labelspacing=0.25)

    # Panel (b): Complexity ratios
    ax2.semilogx(Tb, Bb, color=C_VERM, ls="-", lw=1.6, marker="^", ms=3.8, label=r"Var B $B/V$ ($\leq 10$)")
    ax2.semilogx(Tb, Kb, color=C_ORANGE, ls="-", lw=1.6, marker="v", ms=3.8, label=r"Var B $K/V$ ($\leq 5$)")
    ax2.semilogx(Ta, Ba, color=C_BLUE, ls="-", lw=1.6, marker="s", ms=3.6, label=r"Var A $B/V$ ($\leq 2$)")
    ax2.semilogx(Ta, Ka, color=C_GREEN, ls="-", lw=1.6, marker="o", ms=3.6, label=r"Var A $K/V$ ($\leq 1$)")
    for y_ceil, col in [(10, C_VERM), (5, C_ORANGE), (2, C_BLUE), (1, C_GREEN)]:
        ax2.axhline(y_ceil, color=col, ls=":", lw=0.9, alpha=0.65)
    ax2.set_title(r"(b) Cost ratios vs. proved ceilings")
    ax2.set_xlabel(r"Truncation horizon $T$")
    ax2.set_ylabel(r"Ratio to variation $V(T)$")
    ax2.set_ylim(0.0, 11.0)
    ax2.legend(loc="center right", bbox_to_anchor=(1.0, 0.62), frameon=True, framealpha=0.95, edgecolor="none", fontsize=8.5, handlelength=1.8, labelspacing=0.25)

    save_fig(fig, "fig2_formalgen_crossover")


def make_fig3(oa: dict) -> None:
    e3 = oa["E3"]
    e4 = oa["E4"]["compact_generator_controls"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(WIDTH, 3.60))
    fig.subplots_adjust(left=0.105, right=0.985, bottom=0.145, top=0.88, wspace=0.30)

    # Panel (a): Planted zero controls
    for key, col, mk, lbl_b in [
        ("b=4", C_BLUE, "o", r"$b=4,\ \beta=1/2$ (slope $-0.50$)"),
        ("b=8", C_VERM, "s", r"$b=8,\ \beta=3/4$ (slope $-0.25$)"),
    ]:
        blk = e4[key]
        xs = np.array([r["X_balanced"] for r in blk["rows"]], dtype=float)
        es = np.array([r["E_K_at_X"] for r in blk["rows"]], dtype=float)
        lbs = np.array([r["E_K_lower_bound"] for r in blk["rows"]], dtype=float)
        ax1.loglog(xs, es, color=col, ls="-", lw=1.7, marker=mk, ms=4.2, label=lbl_b)
        ax1.loglog(xs, lbs, color=col, ls="--", lw=1.1, alpha=0.85, label=rf"Thm 1 bound ($b={blk['b']}$)")

    ax1.set_title(r"(a) Planted zeros: $-1/2 \to -1/4$ shift")
    ax1.set_xlabel(r"Balanced scale $\hat{X}_n = K_n / \epsilon_n$")
    ax1.set_ylabel(r"Constructed cost $J_n = \epsilon_n + K_n/\hat{X}_n$")
    ax1.set_ylim(2e-9, 2.5)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95, edgecolor="none", fontsize=8.5, handlelength=1.7, labelspacing=0.25)

    # Panel (b): First 50 Riemann zeros
    zeros = e3["zeros_50"]
    tight_X = e3["tightest_lp_X"]
    tight_row = next(r for r in oa["E2"]["L120_K"] if r["X"] == tight_X)
    tight_prod = tight_row["verification"]["epsilon_arb"]["mid"] * tight_row["verification"]["K_float"]

    gammas = np.array([z["gamma_arb"]["mid"] for z in zeros], dtype=float)
    ratios = np.array([tight_prod / z["eps_K_lb_arb"]["mid"] for z in zeros], dtype=float)

    ax2.semilogy(gammas, ratios, color=C_BLUE, marker="o", ms=3.2, lw=1.1, label=rf"$R_{{\rho_k}}(c^*)$ ($L=120, X={int(tight_X)}$)")
    ax2.axhline(1.0, color=C_VERM, ls="--", lw=1.4, label=r"Thm 1 barrier ($R_{\rho}=1$)")
    ax2.fill_between([gammas[0] - 2, gammas[-1] + 2], 0.2, 1.0, color=C_VERM, alpha=0.08)
    ax2.annotate(
        rf"$\rho_1\ (\gamma_1\approx 14.13)$" + "\n" + rf"$R_{{\rho_1}}\approx {ratios[0]:.1f}$",
        xy=(gammas[0], ratios[0]),
        xytext=(gammas[0] + 28, ratios[0] * 2.2),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#cccccc", alpha=0.95),
    )
    ax2.set_title(r"(b) First 50 Riemann zeros $\rho_1,\dots,\rho_{50}$")
    ax2.set_xlabel(r"Zero height $\gamma_k = \mathrm{Im}\,\rho_k$")
    ax2.set_ylabel(r"Spectral ratio $4\epsilon K / |\mathcal{M}g(\rho_k)|^2$")
    ax2.set_xlim(gammas[0] - 3, gammas[-1] + 3)
    ax2.set_ylim(0.4, ratios.max() * 3.0)
    ax2.legend(loc="lower right", bbox_to_anchor=(0.99, 0.08), frameon=True, framealpha=0.95, edgecolor="none", fontsize=8.5, handlelength=1.7, labelspacing=0.25)

    save_fig(fig, "fig3_spectral_ratios_and_planted_control")


def make_fig4(fg: dict) -> None:
    # Stack (a) over (b) at full 6.50 in width so every box and mutation label renders cleanly at >= 8.5 pt.
    fig = plt.figure(figsize=(WIDTH, 6.75))
    ax1 = fig.add_axes([0.02, 0.50, 0.96, 0.455])
    ax2 = fig.add_axes([0.33, 0.03, 0.65, 0.415])

    # Panel (a): FormalGen StaticFamily compositional crossover diagram
    ax1.set_xlim(-0.05, 10.05)
    ax1.set_ylim(0.0, 6.85)
    ax1.axis("off")
    ax1.set_title("(a) FormalGen typed crossover and Lean v4.12.0 certificates", pad=4)

    def draw_box(x, y, w, h, text, fc, ec):
        box = patches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.10,rounding_size=0.14",
            facecolor=fc, edgecolor=ec, linewidth=1.1,
        )
        ax1.add_patch(box)
        ax1.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=8.5, color=C_DARK, linespacing=1.22)

    draw_box(0.10, 5.15, 4.45, 1.45,
             "Shared prefix (O1–O4)\nMöbius variation → signed round\n→ balance atom (K = Q, B ≤ 2V)",
             "#EEF5FB", C_BLUE)
    draw_box(0.10, 2.75, 4.45, 1.65,
             "Parent A: single-period (Thm 2A)\n" + r"$f_{\mathrm{periodicity}}$ (L = T)" + "\n" + r"$\epsilon \leq (H_{T-1}V+Q)/T$ · 90 decls (PASS)",
             "#E8F6F0", C_GREEN)
    draw_box(5.45, 5.15, 4.45, 1.45,
             "Carry-repair donor (Thm 2B)\n" + r"$f_{\mathrm{carry\_repair}}$ (q = 2T, L = 2T²)" + "\nK ≤ 5V, B ≤ 10V · 40 decls (PASS)",
             "#FFF4E5", C_ORANGE)
    draw_box(5.45, 2.75, 4.45, 1.65,
             "Child B: typed crossover graft\nReplace " + r"$f_{\mathrm{periodicity}}$" + " with\n" + r"$[f_{\mathrm{enter}}, f_{\mathrm{carry\_repair}}, f_{\mathrm{exit}}]$ · 115 decls (PASS)",
             "#FDEEE7", C_VERM)
    draw_box(0.65, 0.25, 8.70, 1.65,
             "Shared suffix (O5–O6): contract upper-bound envelope\n" +
             r"$f_{\mathrm{variational\_cost}}$: $E_K^{\mathrm{ub}} = \epsilon_{\mathrm{ub}} + K/X \leq E_B^{\mathrm{ub}} = \epsilon_{\mathrm{ub}} + B/X$" +
             "\nStaticFamily functoriality · 245 decls total · standard axioms only",
             "#F4EFFA", C_PURPLE)

    arrow_kw = dict(arrowstyle="-|>", lw=1.25, color="#333333", mutation_scale=11)
    ax1.annotate("", xy=(2.32, 4.54), xytext=(2.32, 5.04), arrowprops=arrow_kw)
    ax1.annotate("", xy=(7.68, 4.54), xytext=(7.68, 5.04), arrowprops=dict(arrowstyle="-|>", lw=1.25, color=C_ORANGE, mutation_scale=11))
    ax1.annotate("", xy=(5.33, 3.58), xytext=(4.67, 3.58), arrowprops=dict(arrowstyle="-|>", lw=1.25, ls="--", color=C_VERM, mutation_scale=11))
    ax1.text(5.00, 3.88, "edit", ha="center", va="bottom", fontsize=8.5, color=C_VERM, fontweight="bold")
    ax1.annotate("", xy=(3.35, 2.04), xytext=(2.32, 2.64), arrowprops=arrow_kw)
    ax1.annotate("", xy=(6.65, 2.04), xytext=(7.68, 2.64), arrowprops=arrow_kw)

    # Panel (b): 12-fault mutation benchmark
    mb = fg["mutation_benchmark"]
    faults = mb["faults"]
    labels = [
        "F01 Wrong rounding sign",
        "F02 Missing balance atom",
        "F03 Wrong claimed period",
        "F04 Missing carry branch",
        "F05 Insufficient carry wt.",
        "F06 Endpoint-only trap",
        "F07 Bad denom. clearance",
        r"F08 Missing $p^j$ ($j\geq 2$)",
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
        "Left-limit (naive miss)",
        "LCM integrality",
        r"Legendre $v_p$",
        "Jensen sign",
        "Z3 UNSAT",
        "Mellin zero test",
        "Z3 UNSAT",
    ]

    ys = np.arange(len(labels))[::-1]
    colors = [C_GREEN if c else C_VERM for c in caught]
    ax2.barh(ys, [0.58] * len(labels), color=colors, alpha=0.85, height=0.68, edgecolor="#222222", lw=0.6)
    ax2.set_yticks(ys)
    ax2.set_yticklabels(labels, fontsize=8.5)
    ax2.set_xlim(0, 1.48)
    ax2.set_xticks([])
    ax2.grid(False)
    for y_pos, c_flag, m_txt in zip(ys, caught, mech):
        tag = "CAUGHT" if c_flag else "MISSED"
        ax2.text(0.29, y_pos, tag, ha="center", va="center", color="white", fontweight="bold", fontsize=8.5)
        ax2.text(0.62, y_pos, m_txt, ha="left", va="center", color=C_DARK, fontsize=8.5)
    ax2.set_title(f"(b) 12-fault mutation benchmark ({mb['caught_faults']}/{mb['total_faults']} caught)", x=0.28, pad=6)
    for spine in ("top", "right", "bottom"):
        ax2.spines[spine].set_visible(False)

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
