# Reproducibility Guide

Complete offline verification and regeneration instructions for **Christopher Hamilton**, *The Spectral Cost of Adelic Divisibility: Sharp Variational Trade-Offs Between Factorial-Ratio Complexity and Zeros of the Riemann Zeta Function* (December 2026; version `v1.0.2`, DOI [`10.5281/zenodo.25178503`](https://doi.org/10.5281/zenodo.25178503); evergreen concept DOI [`10.5281/zenodo.25177524`](https://doi.org/10.5281/zenodo.25177524)).

---

## Working Directory

If cloning from the `verified-research` archive repository, enter the experiment subdirectory before running any command below:

```bash
git clone --depth 1 --branch spectral-cost-adelic-divisibility-v1.0.2 \
  https://github.com/hamiltoneyeinc/verified-research.git
cd verified-research/experiments/spectral-cost-adelic-divisibility
```

If unpacking the Zenodo release archive (`spectral-cost-adelic-divisibility-v1.0.2.zip`), enter the extracted `spectral-cost-adelic-divisibility-v1.0.2/` directory. All commands below assume this experiment directory as the working directory.

---

## Part A — Offline Integrity & Independent Verification (Does Not Overwrite Artifacts)

### A.1 Cryptographic Manifest Check

Verify every manuscript file, Lean 4 module, FormalGen certificate/receipt, figure, script, and JSON artifact against the locked SHA-256 manifest:

```bash
sha256sum -c MANIFEST.sha256
```

### A.2 Core Analytic & Number-Theoretic Lean 4 Proofs (`v4.33.1`)

Requires [`elan`](https://github.com/leanprover/elan) with Lean `v4.33.1` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`). On a fresh clone, fetch prebuilt Mathlib `v4.33.1` `.olean` caches first to avoid compiling Mathlib from source:

```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env leanchecker SpectralCost
cd ..
```

**Expected outcome:**
- `lake build` compiles cleanly with zero errors.
- `AxiomAudit.lean` prints axioms for all **213 public theorems and lemmas**; every result uses only standard Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or custom axioms.
- `lake env leanchecker SpectralCost` exits `0`.
- Archived receipt: `artifacts/lean_verification_receipt.json`.

### A.3 Independent Oracle B Cross-Verification (`PARI/GP` + `mpmath` + `Z3`)

Requires Python 3.12+ with `mpmath`, `z3-solver`, and `PARI/GP` (`gp` on `PATH`):

```bash
python3 verifiers/oracle_b_verify.py
```

Audits the archived `artifacts/oracle_a_results.json` across six independent categories (Möbius variation $V(T)$, 26 archived rational certificates across 592,161 exact breakpoints + 400 tail probes, 462 `Z3 QF_LRA` majorization intervals + 13 truncated-integral LP dual relaxations, 50 Riemann zeros + `PARI/GP` cross-check on the first 10, Corollary 4 exact $p$-adic valuations, and planted-zero slopes + 16-variable $N_8$ `UNSAT`). Expected output: exit code `0`, `all_checks_passed=true`, `disagreements_count=0` in `artifacts/oracle_b_verification.json`.

---

## Part B — Full Artifact Regeneration (Optional; Regenerates JSON, Receipts, Figures & PDF)

Full regeneration requires Python 3.12+ with `python-flint`, `highspy`, `numpy`, `matplotlib`, `mpmath`, and `z3-solver`, plus `PARI/GP` (`gp`), `typst` (`0.15.x`), and a local checkout of upstream FormalGen ([`lamm-mit/FormalGen`](https://github.com/lamm-mit/FormalGen), tested at commit `84c9d2a` with Lean `v4.12.0`).

### B.1 Regenerate FormalGen (`v4.12.0`) Certificates & 12-Fault Mutation Suite

Note: the 12-fault mutation benchmark imports `python-flint` / `experiments/run_oracle_a.py` helpers in addition to `z3-solver` and Lean `v4.12.0`:

```bash
git clone https://github.com/lamm-mit/FormalGen.git /tmp/FormalGen
git -C /tmp/FormalGen checkout 84c9d2a
(cd /tmp/FormalGen/lean && lake exe cache get && lake build)
FORMALGEN_ROOT=/tmp/FormalGen python3 formalgen/run_formalgen_suite.py
```

Verifies all three `StaticFamily` certificates against `paper/spectral_cost_adelic_divisibility.typ` (`90 + 40 + 115 = 245` kernel-audited Lean `v4.12.0` declarations, matching `source_sha256` across all three receipts), runs auxiliary `Z3 QF_LRA` interface checks, and runs the 12-fault heterogeneous mutation benchmark (`12/12` detections, `0` false accepts), writing `artifacts/formalgen_suite_results.json`.

### B.2 Regenerate Oracle A Computational Suite (`FLINT/Arb` 80 dps + `HiGHS`)

```bash
python3 experiments/run_oracle_a.py
```

Writes `artifacts/oracle_a_results.json`.

### B.3 Regenerate Figures & Camera-Ready PDF

```bash
python3 experiments/make_figures.py
typst compile paper/spectral_cost_adelic_divisibility.typ paper/spectral_cost_adelic_divisibility.pdf
```

Outputs `paper/figures/fig1..fig4.{pdf,png}` and `paper/spectral_cost_adelic_divisibility.pdf` (26 pages, US Letter; note that fresh Typst compiles match extracted text while PDF metadata timestamps can differ).
