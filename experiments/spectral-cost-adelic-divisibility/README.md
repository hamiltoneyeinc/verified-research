# The Spectral Cost of Adelic Divisibility

**Sharp Variational Trade-Offs Between Factorial-Ratio Complexity and Zeros of the Riemann Zeta Function**

> **Preprint (not yet peer reviewed).** Author: Christopher Hamilton, Independent Researcher ([ORCID `0009-0007-5367-8615`](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`). Apache-2.0 License (full text in [`LICENSE`](LICENSE)).

- **Preprint PDF (27 pages):** [`paper/spectral_cost_adelic_divisibility.pdf`](paper/spectral_cost_adelic_divisibility.pdf) (SHA-256 `75810ea33a88632fe5b4b28615c1810c7521291de7cd9a728a1158667f3b2baf`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25330535`](https://doi.org/10.5281/zenodo.25330535) (evergreen concept DOI: [`10.5281/zenodo.25177524`](https://doi.org/10.5281/zenodo.25177524); historical `v1.0.2`: [`10.5281/zenodo.25178503`](https://doi.org/10.5281/zenodo.25178503))
- **Research Summary Page:** [hamiltoneyeinc.github.io/posts/spectral-cost-adelic-divisibility](https://hamiltoneyeinc.github.io/posts/spectral-cost-adelic-divisibility/)
- **Release Tag:** [`spectral-cost-adelic-divisibility-v1.1.0`](https://github.com/hamiltoneyeinc/verified-research/tree/spectral-cost-adelic-divisibility-v1.1.0/experiments/spectral-cost-adelic-divisibility)

---

## Overview

Chebyshev's elementary method bounds primes via nonnegative balanced rational floor combinations $f_c(t) = \sum_i c_i \lfloor a_i t \rfloor$, which simultaneously realize integral factorial ratios $N_n(c) = \prod_i \lfloor a_i n \rfloor!^{D c_i} \in \mathbb{Z}_{>0}$ via Legendre's formula and yield explicit prime-power inequalities via Stirling's approximation.

This paper and verification archive establish a sharp, unconditional spectral law governing one-sided Chebyshev/factorial majorization of the canonical tent spline $`g(t) = 2(t-1)_+ - 3(t-2)_+ + (t-4)_+`$:

1. **Exact linear height collapse (Proposition 2.3):** Extending the Chebyshev–Landau–Bober reflection identity to rational weights and to the defect $h_c = f_c - g$, every admissible certificate $c \in \mathcal{C}(g)$ satisfies $`\|f_c\|_\infty = \|f_c - g\|_\infty = K(c) = -\sum_i c_i \le B(c) = \sum_i |c_i|`$, collapsing the supremum-norm variational problem $`\mathcal{E}_K(X)`$ to an exact linear program on every finite rational grid.
2. **Unconditional zero-by-zero spectral lower bound & bounded-height floor (Theorem 1 & Corollary 1.1):** Combining critical-strip Mellin continuation with a sharp bathtub rearrangement inequality proves

   ```math
   \varepsilon(c)^\beta K(c)^{1-\beta} \ge \beta\,|\mathcal{M}g(\rho)| > 0, \qquad \mathcal{E}_B(X) \ge \mathcal{E}_K(X) \ge |\mathcal{M}g(\rho)|\left(\frac{\beta}{1-\beta}\right)^{1-\beta} X^{\beta-1}
   ```

   for every nontrivial zero $\rho = \beta + i\gamma$ of $\zeta(s)$. At $\rho_1 \approx \tfrac{1}{2} + 14.134725i$, this forces $\varepsilon(c)K(c) \ge 3.9665\times 10^{-4}$ unconditionally; in particular, bounded-height certificates ($K = 2$) hit a hard floor $\varepsilon \ge 1.9832\times 10^{-4}$ and cannot drive $\varepsilon \to 0$.
3. **Two explicit Möbius-convolution majorant families (Theorems 2A and 2B):** Truncating $G = \mu * g$ at horizon $T \ge 4$ produces Variant A (single-period harmonic bound $`\varepsilon \le (H_{T-1}V(T) + Q(T))/T`$, $`K = Q(T) \le V(T)`$, $`B \le 2V(T)`$) and Variant B (two-scale binary carry-cover refinement on $L = 2T^2$ removing $\log T$: $`K \le 5V(T)`$, $`B \le 10V(T)`$, $`\varepsilon \le (2 + \tfrac{9}{2}\log 2)V(T)/T`$).
4. **Exact variational scaling law for $\Theta = \sup \operatorname{Re}\rho$ (Theorem 3):** Combining Theorem 1, Variant B, and Littlewood–Titchmarsh proves unconditionally (in the manuscript, building on the Lean-checked power bounds)

   ```math
   \lim_{X\to\infty}\frac{\log \mathcal{E}_K(X)}{\log X} = \lim_{X\to\infty}\frac{\log \mathcal{E}_B(X)}{\log X} = \Theta - 1,
   ```

   characterizing RH via inverse variational scales $X_{\min,K}(m), X_{\min,B}(m) = m^{2+o(1)}$ and raw-complexity infima $\kappa_K(m), \kappa_B(m) = m^{1+o(1)}$ (with explicit Hermite–Lindemann non-attainment over rational certificates for large rational $m$).
5. **Factorial-ratio realization, planted-zero sharpness, and real-zero impossibility (Corollary 4, Remark 5, Theorem 5, Proposition 6):** Connects to prime-power sums with $C_{\mathrm{Stirl}} = 3$, proves the exact Jensen upper-bound direction on unit-distance Smith saving, confirms the exact exponent shift $-1/2 \to -1/4$ between planted complex zeros (critical-line $b = 4$ vs. off-line $b = 8$), and proves infeasibility of balanced one-sided majorization under a real critical-strip zero ($N_8$, $\sigma_0 = 3/4$).

All proved theorems are logically independent of unrefereed external December 2026 preprints cited as context.

---

## Verification Architecture & Explicit Scope Boundaries

The analytic and constructive core is machine-checked in Lean 4 (`v4.33.1`); the manuscript derives the exact asymptotic exponent $\Theta - 1$ and RH equivalences from these Lean-checked power bounds together with classical analytic number theory (Littlewood–Titchmarsh).

### 1. Core Analytic & Number-Theoretic Library — Lean 4 (`v4.33.1`, Mathlib `v4.33.1`)

- **3,127 LOC**, **213 publicly audited theorems and lemmas** (+ 11 private helpers) across 8 modules under [`lean/SpectralCost/`](lean/SpectralCost/).
- Passes `lake build`, `#print axioms` via [`lean/AxiomAudit.lean`](lean/AxiomAudit.lean) (`{propext, Classical.choice, Quot.sound}` only; zero `sorry`, `admit`, `native_decide`, or custom axioms), and independent standalone kernel replay `lake env leanchecker SpectralCost` (exit `0`).
- **Explicit boundary (paper-only deductions proved directly in the manuscript, outside Lean 4):** (i) the logarithmic `limsup`/`liminf` passage, Littlewood–Titchmarsh invocation, $X_{\min}$ and $\kappa$ equivalences, and non-attainment remark in Theorem 3 (Lean kernel-checks the underlying power bounds `theorem3_conditional`, `zero_lower_bound`, `critical_line_bound`); (ii) the strict-concavity equality case of Jensen's inequality in Remark 5 (the inequality direction `smith_pressure_le_avg_val` is kernel-checked); (iii) Proposition 6 and the $L = 16$ two-point contradiction; and (iv) the finite-grid Möbius jump-inversion bound $B(c) \le \Sigma(L)K(c)$ in Section 7.2. In addition, `Certificate.lean` allows indexed potentially-repeated frequencies with an unmerged $\ell^1$ sum; merging equal frequencies leaves $f_c, \varepsilon, K$ unchanged and cannot increase $B$, transferring every Lean bound directly to canonical distinct-frequency certificates.

| Lean 4 Module | LOC | Public Thms/Lems | Content |
|---|---:|---:|---|
| [`lean/SpectralCost/Spline.lean`](lean/SpectralCost/Spline.lean) | 131 | 9 | Canonical spline $g$, $\int g/t^2 = \log 2$, $\mathcal{M}g(s)$ & strip nonvanishing |
| [`lean/SpectralCost/Bathtub.lean`](lean/SpectralCost/Bathtub.lean) | 125 | 5 | Sharp bathtub (`bathtub_bound`), `weighted_am_gm_cost`, `half_cost` |
| [`lean/SpectralCost/Certificate.lean`](lean/SpectralCost/Certificate.lean) | 517 | 47 | Reflection antisymmetry, linear height $K(c)$, Mellin continuation, Theorem 1 |
| [`lean/SpectralCost/SinglePeriod.lean`](lean/SpectralCost/SinglePeriod.lean) | 797 | 59 | Möbius inversion, unified `delta_bounds`, Variant A (Theorem 2A) |
| [`lean/SpectralCost/CarryRefinement.lean`](lean/SpectralCost/CarryRefinement.lean) | 489 | 36 | Block carry-cover (`carry_cover_quarter`), Variant B (Theorem 2B) |
| [`lean/SpectralCost/Exponent.lean`](lean/SpectralCost/Exponent.lean) | 238 | 15 | Abel summation & power bounds underlying Theorem 3(1)–(2) |
| [`lean/SpectralCost/FactorialPrime.lean`](lean/SpectralCost/FactorialPrime.lean) | 312 | 20 | Legendre integrality, $C_{\mathrm{Stirl}} = 3$ bound (Cor. 4), Remark 5 Jensen |
| [`lean/SpectralCost/PlantedZero.lean`](lean/SpectralCost/PlantedZero.lean) | 280 | 22 | Compact generator $K_b$, `planted_two_sided` ($X \ge 16$), $-1/2 \to -1/4$ |
| [`lean/SpectralCost.lean`](lean/SpectralCost.lean) + [`lean/AxiomAudit.lean`](lean/AxiomAudit.lean) | 238 | — | Root import & `#print axioms` audit of all 213 public theorems/lemmas |

### 2. Compositional Contract Verification — FormalGen (`v4.12.0`, commit `84c9d2a`)

- **245 kernel-audited Lean `v4.12.0` declarations** across three `StaticFamily` certificates under [`formalgen/`](formalgen/) (`parent_a_single_period`: 90 via byte-preserving `repair_proof`; `carry_repair_donor`: 40; `child_b_two_scale_carry`: 115 via typed substitution `static_parent_crossover`), all using standard axioms `{Classical.choice, Quot.sound, propext}` only. All three archived `verification.json` receipts record top-level `source_sha256 = f206dcb1837024e258f65faaac5a313268b8c8644e7953d3658b4bfa0f10eb4e`, the SHA-256 of the serialized FormalGen source bundle built from the locked `v1.0.2` manuscript `paper/spectral_cost_adelic_divisibility.typ` (file SHA-256 `c4aefe8c34e24e2aed7211c14d3f11725ea68797a156f2559eb6f8086880d304` at tag `spectral-cost-adelic-divisibility-v1.0.2`); `v1.1.0` revises manuscript presentation and figures without altering the Lean proofs, FormalGen contracts, or computational artifacts.
- Verifies algebraic and categorical domain-preservation contracts on typed parameter records; analytic derivations from floor functions and Möbius inversion live in the Lean `v4.33.1` core above.
- Includes auxiliary `Z3 QF_LRA` interface consistency checks, numerical enumeration confirming the $T = 20$ worst-case upper-bound crossover, and a 12-fault heterogeneous mutation benchmark achieving **12/12 detections (0 false accepts)** ([`artifacts/formalgen_suite_results.json`](artifacts/formalgen_suite_results.json)).

### 3. Independent Dual-Oracle Computation

- **Oracle A ([`experiments/run_oracle_a.py`](experiments/run_oracle_a.py)):** `python-flint` (80-digit Arb) + `HiGHS 1.16.0` + exact rational left-limit breakpoint sweeps. Computes E1 ($T \le 512$ Variant A, $T \le 256$ Variant B), E2 ($2\times$ Chebyshev + 92 reconstructed exact rational feasible LP primals on $L \in \{60, 120\}$, $X \in [4, 32768]$ with outward-rounded pure-Arb dual lower bounds: max $L=120$ gap $\le 8.57\times 10^{-9}$ on $`\mathcal{E}_B`$ and $\le 3.46\times 10^{-8}$ on $`\mathcal{E}_K`$ via Möbius jump inversion $`\Sigma(60)=261, \Sigma(120)=602`$), E3 (50 Riemann zeros, $`\min R_{\rho_k} > 410.8108`$), and E4 (planted-zero controls + $`N_8`$ infeasibility).
- **Independent Oracle B ([`verifiers/oracle_b_verify.py`](verifiers/oracle_b_verify.py)):** Disjoint `PARI/GP` + `mpmath` (80 dps) + `Z3 QF_LRA` implementation auditing [`artifacts/oracle_a_results.json`](artifacts/oracle_a_results.json) across six categories — **6/6 PASS, 0 discrepancies** ([`artifacts/oracle_b_verification.json`](artifacts/oracle_b_verification.json)), covering 26 archived certificates (592,161 exact breakpoints + 400 tail probes), 462 `Z3 QF_LRA` intervals + 13 truncated-integral LP relaxations, 50 Riemann zeros, Corollary 4 valuations, and 16-variable $N_8$ `UNSAT`.

---

## Quick Offline Verification

See [`REPRODUCE.md`](REPRODUCE.md) for full working-directory, dependency, and regeneration instructions:

```bash
# Run from experiments/spectral-cost-adelic-divisibility/
# 1. Verify SHA-256 integrity of all archived deliverables
sha256sum -c MANIFEST.sha256

# 2. Rebuild and kernel-replay Lean 4.33.1 proofs (fetch Mathlib cache on fresh clone)
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env leanchecker SpectralCost

# 3. Re-run independent Oracle B verifier against archived Oracle A JSON
cd ..
python3 verifiers/oracle_b_verify.py
```

---

## Release History

- **v1.1.0 (2026-12-17):** Rewrites manuscript presentation for tighter sectioning and typography (concise headings, no lone subsections, no em-dashes, complete publication years/venues with clickable URLs on all preprints and URL-bearing entries, all 8 exhibits cross-referenced) and redraws Figures 1–4 as pure sans-serif vector PDFs with matching 300-DPI PNGs (`Liberation Sans` / `DejaVu Sans` with `8.5 pt` base label/tick/legend typography, zero STIX/serif/Type-3 embedded fonts, deterministic `--creation-timestamp 1797465600` PDF build). Preserves all mathematical results, Lean 4.33.1 proofs (213 public theorems/lemmas), FormalGen Lean 4.12.0 contracts (245 declarations; archived `source_sha256` bundle hash `f206dcb1...` explicitly qualified as bound to locked `v1.0.2` source file `c4aefe8c...`), and Oracle A / Oracle B computational artifacts byte-for-byte.
- **v1.0.2 (2026-12-14):** Locked mathematical, Lean 4.33.1, FormalGen, and dual-oracle release (`10.5281/zenodo.25178503`, 26-page PDF SHA-256 `5712d5eec66c5570f83b01bf4398c15ef1ac0e1c5bd3496486efd0007aaefe18`).

---

## Citation

```bibtex
@misc{hamilton2026spectralcost,
  author       = {Hamilton, Christopher},
  title        = {The Spectral Cost of Adelic Divisibility: Sharp Variational Trade-Offs Between Factorial-Ratio Complexity and Zeros of the Riemann Zeta Function},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.1.0},
  doi          = {10.5281/zenodo.25330535},
  url          = {https://doi.org/10.5281/zenodo.25330535}
}
```

*Disclosure: This preprint has not undergone formal academic peer review. AI tools assisted with proof exploration, software implementation, verification scripting, and manuscript preparation. Independent deterministic checkers (Lean 4 `leanchecker`, FormalGen, FLINT/Arb, PARI/GP, mpmath, and Z3) decided formal and computational verification outcomes, and the author takes sole responsibility for all claims and any remaining errors.*
