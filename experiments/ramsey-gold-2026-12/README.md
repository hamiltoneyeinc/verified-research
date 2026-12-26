# Classical Ramsey Lower Bounds R(6,7) >= 116, R(6,8) >= 138, and R(8,11) >= 461, with Independent Confirmations of R(B4,B7) = 22 and R(B2,B14) = 31

**Author:** Christopher Hamilton (Independent Researcher, ORCID `0009-0007-5367-8615`)  
**Date:** December 19, 2026 (**v1.1.0**, revised December 26, 2026)  
**Archive DOI (v1.1.0):** [`10.5281/zenodo.25657403`](https://doi.org/10.5281/zenodo.25657403) (Concept DOI: [`10.5281/zenodo.25435253`](https://doi.org/10.5281/zenodo.25435253); supersedes `v1.0.0` `10.5281/zenodo.25435254`)  
**Hexagon Preprint:** [`https://hexagonmath.org/abs/2612.04608`](https://hexagonmath.org/abs/2612.04608)  
**License:** CC BY 4.0

## Overview (v1.1.0 Prior-Art Update)

This directory holds the standalone machine-checked verification artifacts accompanying the unified sole-author preprint establishing **two new classical Ramsey lower bounds** by explicit witnesses (`R(6, 7) >= 116`, `R(6, 8) >= 138`), the resulting **Theorem 9 formula corollary** with an explicit 460-vertex graph (`R(8, 11) >= 461`), and **two independent dual-encoder `cake_lpr` book-Ramsey confirmations** (`R(B_4, B_7) = 22` and `R(B_2, B_14) = 31`):

| Target | Prior Bound | Result | Claim Status | Primary Verification Artifact |
|---|---:|---:|---|---|
| `R(6, 7)` | `>= 115` (Exoo–Tatarević) | **`>= 116`** | New record (explicit witness) | `witness_r67_n115.g6` (`115v`, `3,115` red edges, `\|Aut\| = 1`, `K_6 = 0`, `K_7 = 0`, `2` core edges off `Paley(101)`) |
| `R(6, 8)` | `>= 136` (`sharpbound` Dec 17; Mitchell Dec 18); `>= 137` (Hamilton Dec 18) | **`>= 138`** | New record (explicit witness) | `witness_r68_n137.g6` (`137v`, `4,080` red edges, `\|Aut\| = 1`, `K_6 = 0`, `K_8 = 0`, `27` core edges off `Paley(101)`) |
| `R(8, 11)` | `>= 457` (Xu et al. Thm. 9) | **`>= 461`** | Formula corollary (explicit graph) | `witness_r811_n460.g6` (`460v`, explicit 4-copy Theorem 9 complement blowup of `G_115`, exhaustive `red K_8 = 0`, algebraic `blue K_11 = 0`) |
| `R(B_4, B_7)` | `= 22` (J. Yong `23510386`, Oct 20 unrefereed; R. Varfolomeev `25073636`, Dec 11 / PR `#671` Dec 22) | **`= 22`** | Independent confirmation | `b47_b214_verification_summary.json` (6,246 cubes + 15 Lemma P1 cases, dual-encoder `cake_lpr`, 13,205 CNF SHA-256 matches, 654/659 zero-lex spot check) |
| `R(B_2, B_14)` | `= 31` (`laserbear` Lean PR `#603`) | **`= 31`** | Independent confirmation | `b47_b214_verification_summary.json` (`37/37` cubes at `N = 31` & `N = 32`, dual-encoder `cake_lpr`, crediting prior Lean 4 PR `#603`) |

### Revision Note (v1.1.0, December 26, 2026)

- Reclassified `R(B_4, B_7) = 22` from a priority claim to an independent dual-encoder confirmation, crediting J. Yong (`10.5281/zenodo.23510386`, October 20, 2026, unrefereed SAT/LRAT archive, not checked by us) and R. Varfolomeev (`iFrav`, `10.5281/zenodo.25073636`, December 11, 2026; Lean 4 PR `#671`, December 22, 2026).
- Credited `sharpbound` (`beatarxiv` `#119`, December 17, 2026) ahead of W. Mitchell (December 18, 2026) for `R(6, 8) >= 136`.
- Updated the preprint PDF, Figure 1, and `visual_proof_card.png`. All witness files (`witness_*.g6`), `verify_all_witnesses.py`, and frozen legacy `b47_b214_verification_summary.json` (whose historical `v1.0.0` `claim_status` label is superseded by this revision) remain byte-identical to `v1.0.0`. This version supersedes earlier versions and mirrors.

## Quick Verification (< 5 Seconds, Python 3 Standard Library Only)

```bash
sha256sum -c --strict SHA256SUMS.txt
python3 verify_all_witnesses.py
```

`verify_all_witnesses.py` checks all SHA-256 digests, parses all three `graph6` witnesses from scratch, verifies `red K_6 = 0` & `blue K_7 = 0` on `G_115`, `red K_6 = 0` & `blue K_8 = 0` on `G_137`, exact Goodman triangle identities on all three graphs, the exact 4-copy Xu–Xie–Exoo–Radziszowski (2004) Theorem 9 complement construction and exhaustive `red K_8 = 0` on `G_460`, plus 25 deterministic single-edge-flip negative controls (a preselected subset of the 34/30/10 controls reported in the preprint).

## Files

- `ramsey-gold-2026-12_Hamilton_2026.pdf`: Compiled preprint PDF (`v1.1.0`)
- `witness_r67_n115.g6`: Explicit `115`-vertex `(6, 7)`-Ramsey graph (`SHA-256: 7c01d02bc20ebdba2bd0d573e0f4663523fc77b921435cacfe1321dce9b9cd19`)
- `witness_r68_n137.g6`: Explicit `137`-vertex `(6, 8)`-Ramsey graph (`SHA-256: e4524f73152a74856c2ff429d36c5e28be2cc6ea506e5c214ca32d4d9a3b0993`)
- `witness_r811_n460.g6`: Explicit `460`-vertex `(8, 11)`-Ramsey graph (`SHA-256: 1e1b139266e0e96153140e89d47dbb63c9211ef3d87b90d273373e3b63362cae`)
- `verify_all_witnesses.py`: Zero-dependency Python 3 verifier
- `b47_b214_verification_summary.json`: Frozen `v1.0.0` dual-encoder book-Ramsey verification summary (`R(B_4, B_7) = 22` and `R(B_2, B_14) = 31`; historical priority tag superseded by `v1.1.0`)
- `visual_proof_card.png`: Summary card (`1200x675`, `v1.1.0`)
- `README.md` & `SHA256SUMS.txt`: Documentation and strict checksums for all archive files

## Attribution

We thank Prof. Brendan D. McKay (Australian National University) for helpful correspondence on Ramsey search methodology and sharing a `136`-vertex sample pool; the `137`-vertex `(6, 8)` witness was discovered independently. The independent `cake_lpr` confirmation of `R(B_4, B_7) = 22` credits J. Yong (`10.5281/zenodo.23510386`, Oct 20 unrefereed) and R. Varfolomeev (`10.5281/zenodo.25073636`, Dec 11 / PR `#671` Dec 22); the confirmation of `R(B_2, B_14) = 31` credits `laserbear`'s Lean 4 proof in `leaps-in-bounds` PR `#603`.
