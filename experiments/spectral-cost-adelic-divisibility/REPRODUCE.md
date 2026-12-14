# Reproducibility Guide

Complete offline verification and reproduction commands for **Christopher Hamilton**, *The Spectral Cost of Adelic Divisibility: Sharp Variational Trade-Offs Between Factorial-Ratio Complexity and Zeros of the Riemann Zeta Function* (December 2026; DOI [`10.5281/zenodo.25177525`](https://doi.org/10.5281/zenodo.25177525)).

All commands are run from the repository root.

---

## 0. Cryptographic Integrity Check

Verify every manuscript file, Lean 4 module, FormalGen certificate, script, figure, and JSON receipt against the locked SHA-256 manifest:

```bash
sha256sum -c MANIFEST.sha256
```

---

## 1. Core Analytic & Number-Theoretic Lean 4 Proofs (`v4.33.1`)

Requires Lean 4 toolchain `leanprover/lean4:v4.33.1` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib v4.33.1 oleans
lake build
lake env lean AxiomAudit.lean
lake env leanchecker SpectralCost
```

**Expected outcome:**
- `lake build` compiles cleanly with zero errors.
- `AxiomAudit.lean` prints axioms for all 213 public theorems and lemmas; every result uses only standard Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or custom axioms.
- `lake env leanchecker SpectralCost` exits `0`.
- Archived receipt: `artifacts/lean_verification_receipt.json`.

---

## 2. FormalGen (`v4.12.0`) Compositional Contract Verification

The three verified Lean `v4.12.0` `StaticFamily` certificates (`90 + 40 + 115 = 245` audited declarations) and their verification receipts are archived under `formalgen/`:
- `formalgen/parent_a_single_period/repaired/certificate.lean`
- `formalgen/carry_repair_donor/certificate.lean`
- `formalgen/child_b_two_scale_carry/certificate.lean`

To re-run the full FormalGen verification and 12-fault mutation suite against a local checkout of upstream FormalGen (tested at commit `84c9d2a`, Lean `v4.12.0`, Python with `z3-solver`):

```bash
FORMALGEN_ROOT=/path/to/FormalGen python3 formalgen/run_formalgen_suite.py
```

Archived receipt: `artifacts/formalgen_suite_results.json` (`12/12` mutation detections, `0` false accepts).

---

## 3. Dual-Oracle Computational Suite

Requires Python 3.12+ with `python-flint`, `highspy`, `numpy`, `matplotlib`, `mpmath`, `z3-solver`, and `PARI/GP` (`gp` on `PATH`).

### 3.1 Oracle A (`FLINT/Arb` 80 dps + `HiGHS` + exact rational sweeps)

```bash
python3 experiments/run_oracle_a.py
```

Writes `artifacts/oracle_a_results.json`.

### 3.2 Independent Oracle B (`PARI/GP` + `mpmath` 80 dps + `Z3 QF_LRA`)

```bash
python3 verifiers/oracle_b_verify.py
```

Audits `artifacts/oracle_a_results.json` across six independent categories (Möbius variation $V(T)$, 26 archived rational certificates across 592,161 exact breakpoints + 400 tail probes, 462 `Z3 QF_LRA` majorization intervals + 13 truncated-integral LP dual relaxations, 50 Riemann zeros + `PARI/GP` cross-check on the first 10, Corollary 4 exact $p$-adic valuations, and planted-zero slopes + 16-variable $N_8$ `UNSAT`). Expected output: exit code `0`, `all_checks_passed=true`, `disagreements_count=0` in `artifacts/oracle_b_verification.json`.

---

## 4. Figures & Camera-Ready PDF Compilation

Requires `typst` (`0.15.x`) and `matplotlib`:

```bash
python3 experiments/make_figures.py
cd paper
typst compile spectral_cost_adelic_divisibility.typ spectral_cost_adelic_divisibility.pdf
```

Outputs `paper/figures/fig1..fig4.{pdf,png}` and `paper/spectral_cost_adelic_divisibility.pdf` (25 pages, US Letter).
