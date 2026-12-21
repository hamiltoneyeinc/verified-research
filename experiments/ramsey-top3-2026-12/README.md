# Three Machine-Checked Ramsey Results: R(B_6, B_12) <= 37, R(B_3, B_15) = 34 and R(3, 20) >= 113

**Author:** Christopher Hamilton (Independent Researcher, ORCID [`0009-0007-5367-8615`](https://orcid.org/0009-0007-5367-8615))  
**Date:** December 20, 2026  
**Archive DOI:** `https://doi.org/10.5281/zenodo.25467818`  
**Companion Page:** `https://hamiltoneyeinc.github.io/posts/ramsey-top3-20261220/`  
**Prior Day-1 Work:** [Zenodo `10.5281/zenodo.25435254`](https://doi.org/10.5281/zenodo.25435254) | [Hexagon `2612.04608`](https://hexagonmath.org/abs/2612.04608) | [`ramseygraphs.org/writeup/8`](https://www.ramseygraphs.org/writeup/8)  
**License:** CC BY 4.0 (manuscript, data, figures) and MIT (verification scripts and Lean 4 source code)

## Overview

This directory holds the standalone machine-checked verification artifacts accompanying the unified sole-author preprint establishing three new Ramsey theory bounds:

| Target | Prior Bound (Dec 18, 2026) | New Result | Verification Tier | Primary Artifact |
|---|---:|---:|---|---|
| `R(B_6, B_12)` | `[36, 38]` (Rousseau–Sheehan 1978 / `laserbear` Dec 18, 2026) | **`<= 37`** (`[36, 37]`, gap `1`) | Pure-kernel Lean 4 (`v4.33.1`), zero SAT | [`lean_b612/BookRamsey612.lean`](lean_b612/BookRamsey612.lean) (`14` files, `0` `sorry`, `leanchecker` PASS) |
| `R(B_3, B_15)` | `[34, 35]` (`laserbear` Dec 18, 2026; Rousseau–Sheehan `<= 39`) | **`= 34`** (exact closure) | Pure-kernel Lean 4 (`17` files) + dual zero-shared-code `cake_lpr` (`13,152` proofs) | [`lean_sat_reductions/`](lean_sat_reductions/) + [`receipts/target3_b315_closure_receipt.json`](receipts/target3_b315_closure_receipt.json) + [`witnesses/book-ramsey-3-15-lower-34.g6`](witnesses/book-ramsey-3-15-lower-34.g6) |
| `R(3, 20)` | `>= 111` (Exoo 2006) / `>= 112` (BEFS) | **`>= 113`** (`+2` / `+1`) | Three independent exact clique verifiers + `18,648`-pair mutant sweep | [`witnesses/3-20-112-1.g6`](witnesses/3-20-112-1.g6), [`witnesses/3-20-112-2.g6`](witnesses/3-20-112-2.g6), [`witnesses/3-20-112-3.g6`](witnesses/3-20-112-3.g6) |

## Reproducibility Commands

### 1. Check Integrity Digests and Verify All Graph6 Witnesses (Zero Dependencies)

```bash
sha256sum -c SHA256SUMS.txt
python3 verify_all_witnesses.py --dir witnesses
```

`verify_all_witnesses.py` uses only the Python 3 standard library. It verifies the SHA-256 digests, parses all three `112`-vertex triangle-free `(3, 20)` witnesses (`3-20-112-{1,2,3}.g6`), verifies zero triangles and exact independence number `alpha(G) = 19` (alongside a deliberate triangle-mutant negative control), and re-verifies the `33`-vertex `(B_3, B_15)` lower-bound witness of `laserbear` (`194` edges, max red codegree `2`, max blue codegree `14`).

### 2. Replay the Pure-Kernel Lean 4 Proofs (`v4.33.1`)

```bash
# Theorem 1: R(B_6, B_12) <= 37 (zero SAT search)
cd lean_b612
lake build BookRamsey612
lake env leanchecker BookRamsey612

# Theorem 2 Lean 4 reductions & Global6P2Kill (17 files)
cd ../lean_sat_reductions
lake build SATReductions
lake env leanchecker SATReductions
```

Both Lean 4 projects compile with zero `sorry`, zero `native_decide`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

### 3. Rebuild the Preprint PDF (from the Zenodo / arXiv Source Bundle)

```bash
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
bibtex main
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
SOURCE_DATE_EPOCH=1797811200 pdflatex -interaction=nonstopmode main.tex
```

## Directory Layout

- `ramsey-top3-2026-12_Hamilton_2026.pdf`: Compiled preprint PDF
- `lean_b612/`: Complete `14`-file Lean 4 (`v4.33.1`) proof of `R(B_6, B_12) <= 37` (`BookRamsey612.ramsey_book_6_12_le_37`)
- `lean_sat_reductions/`: Complete `17`-file Lean 4 (`v4.33.1`) formalization of `R(B_3, B_15) <= 34` degree bounds, `9` outright root eliminations, exact pinned-matrix reductions (`C_6..C_10`, `TwoZeroP2`, `TwoZeroP2Refine`), and global degree-12 rerooting kill (`Global6P2Kill`)
- `witnesses/`: Three pairwise non-isomorphic `112`-vertex triangle-free `(3, 20)` witnesses (`3-20-112-{1,2,3}.g6`) and the `33`-vertex `(B_3, B_15)` lower-bound witness (`book-ramsey-3-15-lower-34.g6`, crediting `laserbear` 2026)
- `receipts/`: Machine-checked verification receipts (`target1_b612_lean_receipt.json`, `b315_lean_all_receipt.json`, `b315_lower33_receipt.json`, `target3_b315_closure_receipt.json`, `r320_bonus_gate_receipt.json`)
- `verify_all_witnesses.py`: Zero-dependency Python 3 exact witness verifier
- `visual_proof_card.png`: Summary card (`1200x675`)
- `LICENSE`: Dual CC BY 4.0 / MIT license
- `SHA256SUMS.txt`: Checksums for all files in this directory

## Attribution & Citation

- For `R(B_3, B_15) = 34`, both the `33`-vertex `194`-edge tabu-search lower-bound witness (`34`, a `4`-edge spanning subgraph of the `198`-edge `12`-regular $K_{4,3,3}$ incidence graph) and the prior Lean 4 upper bound (`35`) are explicitly credited to `laserbear` (April / December 18, 2026, `leaps-in-bounds`).
- For `R(B_6, B_12) <= 37`, the `35`-vertex cyclic-block lower bound (`36`) tightening published `[35, 38]` to `[36, 38]` is explicitly credited to `laserbear` (December 18, 2026, `leaps-in-bounds`).
- `R(B_3, B_14) <= 32` remains open and is not claimed in this paper; only its Lean 4 degree-11 branch reduction is included in `lean_sat_reductions/` for future work.

```bibtex
@misc{hamilton2026ramseytop3,
  author       = {Hamilton, Christopher},
  title        = {Three Machine-Checked Ramsey Results: R(B6, B12) <= 37, R(B3, B15) = 34 and R(3, 20) >= 113},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25467818},
  url          = {https://doi.org/10.5281/zenodo.25467818}
}
```
