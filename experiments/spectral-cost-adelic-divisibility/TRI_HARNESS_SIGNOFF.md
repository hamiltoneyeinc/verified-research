# Verification & Internal Cross-Family Audit Record

## Version `v1.1.0` Rule 18 Presentation & Vector Figure Release Sign-Off (2026-12-17)

- **Manuscript (`v1.1.0`):** `paper/spectral_cost_adelic_divisibility.pdf` (27 pages, US Letter, 0 compiler warnings, deterministic `--creation-timestamp 1797465600`)
- **Locked `v1.1.0` PDF SHA-256:** `75810ea33a88632fe5b4b28615c1810c7521291de7cd9a728a1158667f3b2baf`
- **Zenodo DOI (`v1.1.0`):** `10.5281/zenodo.25330535` (evergreen concept DOI: `10.5281/zenodo.25177524`; historical `v1.0.2`: `10.5281/zenodo.25178503`)
- **Date:** 2026-12-17

| Independent Family | Model / Configuration | Verdict | Key Verification Scope |
|---|---|---|---|
| Anthropic Claude | Claude Opus 5.5 (`xhigh`, read-only R1–R2) | `VERDICT: APPROVED` | Complete `v1.0.2 -> v1.1.0` diff fidelity check (zero dropped theorems, formulas, constants, or caveats), FormalGen bundle hash (`f206dcb1...`) vs. `v1.0.2` source file hash (`c4aefe8c...`) consistency, `REPRODUCE.md` overwrite warnings, Rule 18 compliance |
| Google Gemini | Gemini 4 Neon (`XHigh`) | `APPROVED` | Zero-STIX pure sans-serif vector figures (`Liberation Sans` / `DejaVu Sans` verified by `pdffonts` across 4/4 PDFs), Rule 18 `check_paper_style` (`ok=True`, 0 violations), 100%-zoom visual inspection, `qpdf --check`, Oracle B replay (`6/6 PASS`, `0` discrepancies), `44/44` experiment `MANIFEST.sha256` & `6/6` root `SHA256SUMS` |
| OpenAI Codex | Codex Astra (`xhigh`, stateless council R1–R3) | `VERDICT: APPROVED` | Exact tag verification against `spectral-cost-adelic-divisibility-v1.0.2` (`27/27` protected files byte-identical), independent reconstruction of FormalGen bundle hash `f206dcb1...`, 500/500 plotted vertices across 27 series within `10^-6` PDF pt of Oracle A, 88/88 PDF link destinations, 0 HIGH / 0 MED / 0 LOW |

**Unanimous Tri-Harness Verdict (`v1.1.0`): 3–0 `APPROVED`.**

---

## Historical `v1.0.2` Release Record (2026-12-14)

*(The table below records the locked `v1.0.2` verification and audit baseline. All Lean 4.33.1 proofs, FormalGen Lean 4.12.0 contracts/receipts, and Oracle A/B computational artifacts are carried forward unchanged into `v1.1.0`, which revises manuscript presentation and figures only; see `README.md` for the `v1.1.0` PDF SHA-256 and DOI `10.5281/zenodo.25330535`.)*

- **Historical `v1.0.2` Manuscript:** `paper/spectral_cost_adelic_divisibility.pdf` at tag `spectral-cost-adelic-divisibility-v1.0.2` (26 pages, US Letter, 0 compiler warnings)
- **Locked `v1.0.2` PDF SHA-256:** `5712d5eec66c5570f83b01bf4398c15ef1ac0e1c5bd3496486efd0007aaefe18`
- **Zenodo DOI (`v1.0.2`):** `10.5281/zenodo.25178503` (evergreen concept DOI: `10.5281/zenodo.25177524`)
- **Date:** 2026-12-14

## Deterministic Verification Oracles

| Layer | Independent Tooling | Outcome | Evidence Artifact |
|---|---|---|---|
| Analytic & Number-Theoretic Core | Lean 4 `v4.33.1`, Mathlib `v4.33.1`, `lake env leanchecker` | **PASS** — 213 public theorems/lemmas (+ 11 private helpers), standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry` | `artifacts/lean_verification_receipt.json` |
| Compositional Contract Crossover | Upstream FormalGen ([`lamm-mit/FormalGen`](https://github.com/lamm-mit/FormalGen), commit `84c9d2a`), Lean `v4.12.0`, `Z3` | **PASS** — 245 audited declarations across 3 `StaticFamily` certificates matching the serialized source bundle of locked `v1.0.2` `paper/spectral_cost_adelic_divisibility.typ` (`source_sha256` `f206dcb1...` 3/3 matched), standard axioms only; 12/12 mutation detections (0 false accepts) | `artifacts/formalgen_suite_results.json` |
| Primary Numerical & Exact Sweep Suite | Oracle A (`python-flint` 80-digit Arb, `HiGHS 1.16.0`, exact `Fraction`) | **PASS** — full-period sweeps on all Variant A ($T \le 512$), Variant B ($T \le 24$), and 92 reconstructed LP primals ($L \in \{60, 120\}$); outward-rounded pure-Arb dual gaps $\le 8.57\times 10^{-9}$ ($\mathcal{E}_B$) and $\le 3.46\times 10^{-8}$ ($\mathcal{E}_K$, $\Sigma(60)=261, \Sigma(120)=602$) | `artifacts/oracle_a_results.json` |
| Independent Cross-Verification | Oracle B (`PARI/GP`, `mpmath` 80 dps, `Z3 QF_LRA`) | **PASS (6/6 categories, 0 discrepancies)** — 26 archived certs (592,161 exact breakpoints + 400 tail probes), 462 SMT intervals + 13 truncated-integral LP duals, 50 zeros, Cor. 4 valuations, 16-variable $N_8$ `UNSAT` | `artifacts/oracle_b_verification.json` |

## Internal Cross-Family Adversarial Review Rounds

*(Internal multi-model audit lanes executed locally; model identifiers below reflect the local harness seat names used during development and do not substitute for formal academic peer review.)*

| Internal Audit Lane | Scope Checked | Key Catches Resolved Before `v1.0.2` |
|---|---|---|
| OpenAI Codex lane (4 rounds, read-only) | Proofs, code, JSON artifacts, Lean/FormalGen receipts, exact rational LP reconstruction, and live public surfaces | Caught draft Theorem 2B $\Delta_T$ proof gap (repaired via Lean `delta_bounds`), un-corrected height dual fields (resolved via Möbius jump-inversion correction $\Sigma(L)$ with 0/46 contradictions vs. exact $K=2$ witnesses), raw-complexity non-attainment ($\kappa_K, \kappa_B$), inverse-scale RH converse, Table 3 outward rounding, Bober Lemma 3.4 attribution, exact divisor sums $\Sigma(60)=261, \Sigma(120)=602$, FormalGen receipt `source_sha256` provenance alignment, Figure 3 vertical-axis clipping, landing-page Figure 3 & near-optimal LP wording, verbatim Apache-2.0 text, and Lean-vs-paper link-preview precision. Found no remaining mathematical errors in the theorems. |
| Anthropic Claude lane (2 rounds, read-only) | Independent line-by-line proof re-derivation, numerical reconciliation, bibliographic check, and live public surfaces | Re-derived every proof from Lemma 2.1 through Proposition 6 and §7.2 without finding mathematical errors; independently flagged $\Sigma(60)=261, \Sigma(120)=602$ and notation clash with $D$, explicit preconditions for $\kappa$ non-attainment, canonical distinct-frequency Definition 2.2, self-contained Smith saving definition in Remark 5, missing in-PDF AI disclosure, link-preview Lean scope wording, verbatim Apache-2.0 license, on-line $b=4$ wording, Theorem 2A/2B numbering, and consistent affiliation. All resolved in `v1.0.2`. |
| Google Gemini lane | Lead synthesis, Lean/FormalGen/dual-oracle integration, 25-page visual PDF layout audit, and live publication/link verification | Caught Typst precedence and pagination traps (including Lemma 2.5 QED orphaning), fixed GitHub inline math delimiters (0 unrendered `$`), synchronized all live GitHub/Zenodo/Pages endpoints, and verified live HTTP 200 & SHA-256 parity. |

*Note: Internal AI review rounds are a development quality gate only and do not constitute academic peer review. The author takes sole responsibility for all claims and any remaining errors.*
