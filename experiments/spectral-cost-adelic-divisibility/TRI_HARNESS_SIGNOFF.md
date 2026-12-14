# Verification & Cross-Family Audit Record

- **Manuscript:** `paper/spectral_cost_adelic_divisibility.pdf` (25 pages, US Letter, 0 compiler warnings)
- **Locked PDF SHA-256:** `6a01784dcbf886b579ded0bd7828c473bfa9b91e8162f37335d9d8144267f82f`
- **Zenodo DOI (`v1.0.1`):** `10.5281/zenodo.25177525` (concept DOI: `10.5281/zenodo.25177524`)
- **Date:** 2026-12-14

## Deterministic Verification Oracles

| Layer | Independent Tooling | Outcome | Evidence Artifact |
|---|---|---|---|
| Analytic & Number-Theoretic Core | Lean 4 `v4.33.1`, Mathlib `v4.33.1`, `lake env leanchecker` | **PASS** — 213 public theorems/lemmas (+ 11 private helpers), standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry` | `artifacts/lean_verification_receipt.json` |
| Compositional Contract Crossover | Upstream FormalGen (`84c9d2a`), Lean `v4.12.0`, `Z3` | **PASS** — 245 audited declarations across 3 `StaticFamily` certificates, standard axioms only; 12/12 mutation detections (0 false accepts) | `artifacts/formalgen_suite_results.json` |
| Primary Numerical & Exact Sweep Suite | Oracle A (`python-flint` 80-digit Arb, `HiGHS 1.16.0`, exact `Fraction`) | **PASS** — full-period sweeps on all Variant A ($T \le 512$), Variant B ($T \le 24$), and 92 LP primals ($L \in \{60, 120\}$); outward-rounded pure-Arb dual gaps $\le 8.57\times 10^{-9}$ ($\mathcal{E}_B$) and $\le 3.46\times 10^{-8}$ ($\mathcal{E}_K$, $\Sigma(60)=261, \Sigma(120)=602$) | `artifacts/oracle_a_results.json` |
| Independent Cross-Verification | Oracle B (`PARI/GP`, `mpmath` 80 dps, `Z3 QF_LRA`) | **PASS (6/6 categories, 0 discrepancies)** — 26 archived certs (592,161 exact breakpoints + 400 tail probes), 462 SMT intervals + 13 truncated-integral LP duals, 50 zeros, Cor. 4 valuations, 16-variable $N_8$ `UNSAT` | `artifacts/oracle_b_verification.json` |

## Cross-Family Adversarial Referee Rounds

| Family / Reviewer | Audit Scope | Key Catches Resolved Before Release |
|---|---|---|
| OpenAI Codex (`gpt-6.3-astra`, `xhigh`, 3 rounds) | Full read-only proof, code, JSON, Lean, FormalGen, and independent rational active-set LP reconstruction | Caught draft Theorem 2D $\Delta_T$ proof gap (repaired using Lean `delta_bounds`), un-corrected height dual fields (resolved via Möbius jump-inversion correction $\Sigma(L)$ with 0/46 contradictions vs. exact $K=2$ witnesses), raw-complexity non-attainment ($\kappa_K, \kappa_B$), inverse-scale RH converse, Table 3 outward rounding, Bober Lemma 3.4 & historical attribution, and exact divisor sums $\Sigma(60)=261, \Sigma(120)=602$. Recommended acceptance after final 4 localized edits (all applied). |
| Anthropic Claude (`claude-opus-5-5`, `xhigh`) | Independent line-by-line mathematical proof check, numerical reconciliation, scope & citation audit | Independently verified every mathematical proof from Lemma 2.1 through Proposition 6 and §7.2; independently flagged $\Sigma(60)=261, \Sigma(120)=602$ and notation clash with $D$, explicit preconditions for $\kappa$ non-attainment, canonical distinct-frequency Definition 2.2, explicit unrefereed status of external December 2026 preprints, self-contained Smith saving definition in Remark 5, and complete Lean-vs.-paper scope list. All applied. |
| Google Gemini (`gemini-4-neon`, `XHigh`) | Lead synthesis, Lean/FormalGen/dual-oracle integration, 25-page visual PDF layout & Typst math-precedence audit | Caught Typst `/` vs. `|...|` and `log` precedence traps via page-by-page visual audit, verified exact outward rounding and 25-page print balance, sanitized public repository, and executed live publication & endpoint checks. |

*Note: Adversarial AI referee rounds are an internal quality gate and do not substitute for formal academic peer review.*
