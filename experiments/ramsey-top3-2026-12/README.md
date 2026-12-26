# Three Machine-Checked Ramsey Results: R(B_6, B_12) <= 37, R(B_3, B_15) = 34 and R(3, 20) >= 113

**Author:** Christopher Hamilton (Independent Researcher, ORCID [`0009-0007-5367-8615`](https://orcid.org/0009-0007-5367-8615))  
**Date:** December 20, 2026 (**v1.1.0**, revised December 26, 2026)  
**Archive DOI (v1.1.0):** [`10.5281/zenodo.25657407`](https://doi.org/10.5281/zenodo.25657407) (Concept DOI: [`10.5281/zenodo.25467817`](https://doi.org/10.5281/zenodo.25467817); supersedes `v1.0.0` `10.5281/zenodo.25467818`)  
**Companion Page:** [`https://hamiltoneyeinc.github.io/posts/ramsey-top3-20261220/`](https://hamiltoneyeinc.github.io/posts/ramsey-top3-20261220/)  
**Prior Day-1 Work:** [Zenodo Concept `10.5281/zenodo.25435253`](https://doi.org/10.5281/zenodo.25435253) (`v1.1.0`: `10.5281/zenodo.25657403`) | [Hexagon `2612.04608`](https://hexagonmath.org/abs/2612.04608) | [`ramseygraphs.org/writeup/8`](https://www.ramseygraphs.org/writeup/8)  
**License:** CC BY 4.0 (manuscript, data, figures) and MIT (verification scripts and Lean 4 source code)

## Overview (v1.1.0 Status & Attribution Update)

This directory holds the standalone machine-checked verification artifacts accompanying the unified sole-author preprint establishing one strict pure-Lean upper bound (`R(B_6, B_12) <= 37`), one paired exact closure (`R(B_3, B_15) = 34`), and three explicit 112-vertex witnesses proving `R(3, 20) >= 113` (best bound Dec 20–23, 2026; subsequently superseded on Dec 23, 2026 by James A. Liu / `jamesal1` establishing `R(3, 20) >= 115`):

| Target | Prior Bound (Dec 18, 2026) | Result & Status | Verification Tier | Primary Artifact |
|---|---:|---:|---|---|
| `R(B_6, B_12)` | `[36, 38]` (Rousseau–Sheehan 1978 / `laserbear` Dec 18) | **`<= 37`** (`[36, 37]`, active strict upper) | Pure-kernel Lean 4 (`v4.33.1`), zero SAT | [`lean_b612/BookRamsey612.lean`](lean_b612/BookRamsey612.lean) (`11` Lean modules + `3` config files, `0` `sorry`, `leanchecker` PASS) |
| `R(B_3, B_15)` | `[34, 35]` (`laserbear` Dec 18; Rousseau–Sheehan `<= 39`) | **`= 34`** (paired exact closure; subsequent pure-Lean conf. by `dschobel` PR `#641`) | Pure-kernel Lean 4 (`15` Lean modules + `3` config/manifest files; `17` receipt entries) + dual `cake_lpr` (`13,152` proofs) | [`lean_sat_reductions/`](lean_sat_reductions/) + [`receipts/target3_b315_closure_receipt.json`](receipts/target3_b315_closure_receipt.json) + [`witnesses/book-ramsey-3-15-lower-34.g6`](witnesses/book-ramsey-3-15-lower-34.g6) |
| `R(3, 20)` | `>= 111` (Exoo 2006) / `>= 112` (BEFS) | **`>= 113`** (Dec 20–23; **superseded Dec 23 by `jamesal1` `>= 115`**) | Three independent exact clique verifiers + `18,648`-pair mutant sweep | [`witnesses/3-20-112-1.g6`](witnesses/3-20-112-1.g6), [`witnesses/3-20-112-2.g6`](witnesses/3-20-112-2.g6), [`witnesses/3-20-112-3.g6`](witnesses/3-20-112-3.g6) |

### Revision Note (v1.1.0, December 26, 2026)

- Dated `R(3, 20) >= 113` clearly and recorded its December 23, 2026 (07:02:53 UTC) supersession by James A. Liu (`jamesal1`, `jamesal1/ramsey_records` v1.1.0, 114-vertex 981-edge graph `K3_K20_n114.g6`) establishing `R(3, 20) >= 115` (live surveyed interval `[115, 145]`).
- Credited `dschobel` (`leaps-in-bounds` PR `#641`, December 21, 2026, 11:22:47 UTC) for the subsequent pure-kernel Lean 4 confirmation of `R(B_3, B_15) <= 34` (which explicitly disclaimed numerical priority behind our Dec 21 01:07:14 UTC hybrid closure `#634`).
- Clarified exact file counts (`11+3` for `lean_b612`; `15+3` / `17` receipt entries for `lean_sat_reductions`), replaced vendor labels in the manuscript with neutral disclosures, and updated Figure 1(b) and `visual_proof_card.png`.
- All Lean 4 modules, witnesses, verifiers, and legacy receipts (including frozen `receipts/priority_check_live.json`, whose historical `v1.0.0` snapshot is superseded here) remain byte-identical to `v1.0.0`.

## Reproducibility Commands

### 1. Check Integrity Digests and Verify All Graph6 Witnesses (Zero Dependencies)

```bash
sha256sum -c --strict SHA256SUMS.txt
python3 verify_all_witnesses.py --dir witnesses
```

### 2. Replay the Pure-Kernel Lean 4 Proofs (`v4.33.1`)

```bash
# Theorem 1: R(B_6, B_12) <= 37 (zero SAT search)
cd lean_b612
lake build BookRamsey612
lake env leanchecker BookRamsey612

# Theorem 2 Lean 4 reductions & Global6P2Kill (15 Lean modules + 3 config/manifest files)
cd ../lean_sat_reductions
lake build SATReductions
lake env leanchecker SATReductions
```

Both Lean 4 projects compile with zero `sorry`, zero `native_decide`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

### 3. Rebuild the Preprint PDF (from the Zenodo Source Bundle)

```bash
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
bibtex main
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
```

## Directory Layout

- `ramsey-top3-2026-12_Hamilton_2026.pdf`: Compiled preprint PDF (`v1.1.0`)
- `lean_b612/`: `11` Lean 4 (`v4.33.1`) modules + `3` configuration files proving `R(B_6, B_12) <= 37` (`BookRamsey612.ramsey_book_6_12_le_37`)
- `lean_sat_reductions/`: `15` Lean 4 (`v4.33.1`) modules + `3` configuration/manifest files (`17` receipt entries) formalizing `R(B_3, B_15) <= 34` reductions and `Global6P2Kill`
- `witnesses/`: Three pairwise non-isomorphic `112`-vertex triangle-free `(3, 20)` witnesses (`3-20-112-{1,2,3}.g6`) and the `33`-vertex `194`-edge `(B_3, B_15)` lower-bound witness (`book-ramsey-3-15-lower-34.g6`, crediting `laserbear` 2026)
- `receipts/`: Frozen `v1.0.0` machine-checked verification receipts
- `verify_all_witnesses.py`: Zero-dependency Python 3 exact witness verifier
- `visual_proof_card.png`: Summary card (`1200x675`, `v1.1.0`)
- `LICENSE`: Dual CC BY 4.0 / MIT license
- `SHA256SUMS.txt`: Strict checksums for all files in this directory

## Attribution & Citation

- For `R(B_3, B_15) = 34`, both the `33`-vertex `194`-edge tabu-search lower-bound witness (`34`, a `4`-edge spanning subgraph of the `198`-edge `12`-regular $K_{4,3,3}$ incidence graph) and the prior Lean 4 upper bound (`35`) are credited to `laserbear` (April / December 18, 2026, `leaps-in-bounds`); the subsequent pure-kernel Lean 4 upper proof is credited to `dschobel` (December 21, 2026, PR `#641`).
- For `R(B_6, B_12) <= 37`, the `35`-vertex cyclic-block lower bound (`36`) tightening published `[35, 38]` to `[36, 38]` is credited to `laserbear` (December 18, 2026, `leaps-in-bounds`).
- For `R(3, 20)`, James A. Liu (`jamesal1`) supplied the `108`-vertex `(3, 19)` seed (`3-19-108-1`) and subsequently superseded our `>= 113` bound with `R(3, 20) >= 115` (`K3_K20_n114.g6`, December 23, 2026).
- `R(B_3, B_14) <= 32` remains open and is not claimed in this paper; only its Lean 4 degree-11 branch reduction is included in `lean_sat_reductions/` for future work.

```bibtex
@misc{hamilton2026ramseytop3,
  author       = {Hamilton, Christopher},
  title        = {Three Machine-Checked Ramsey Results: R(B6, B12) <= 37, R(B3, B15) = 34 and R(3, 20) >= 113},
  year         = {2026},
  month        = dec,
  version      = {1.1.0},
  doi          = {10.5281/zenodo.25657407},
  url          = {https://doi.org/10.5281/zenodo.25657407},
  note         = {Concept DOI 10.5281/zenodo.25467817; R(3,20) >= 113 superseded Dec 23 by jamesal1 >= 115}
}
```
