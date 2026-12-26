# Two Explicit 136-Vertex (6,8)-Ramsey Graphs Proving R(6,8) >= 137

[![License: MIT (Code)](https://img.shields.io/badge/Code_License-MIT-blue.svg)](LICENSE)
[![License: CC BY 4.0 (Data & Paper)](https://img.shields.io/badge/Data_%26_Paper-CC_BY_4.0-lightgrey.svg)](LICENSE-DATA)
[![Zenodo DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25657406-0071BC.svg)](https://doi.org/10.5281/zenodo.25657406)
[![Preprint PDF](https://img.shields.io/badge/Preprint-paper%2Fmain.pdf-0071BC.svg)](paper/main.pdf)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--5367--8615-A6CE39.svg)](https://orcid.org/0009-0007-5367-8615)

**Author:** Christopher Hamilton (Independent Researcher, ORCID `0009-0007-5367-8615`)  
**Zenodo Archive (v1.1.0):** [`10.5281/zenodo.25657406`](https://doi.org/10.5281/zenodo.25657406) (Concept DOI: [`10.5281/zenodo.25392678`](https://doi.org/10.5281/zenodo.25392678); supersedes `v1.0.0` `10.5281/zenodo.25392679`)  
**Supersession Notice:** This December 18, 2026 bound (`R(6,8) >= 137`) was superseded one day later by our explicit 137-vertex witness establishing **`R(6,8) >= 138`** ([`experiments/ramsey-gold-2026-12/`](../ramsey-gold-2026-12/), Zenodo `10.5281/zenodo.25435254`, `v1.1.0` `10.5281/zenodo.25657403`, Concept `10.5281/zenodo.25435253`).  
**Acknowledgement & Partial Credit:** Prof. Brendan D. McKay (Australian National University), for December 18, 2026 search-strategy advice that guided the search pipeline from `n = 134` to `n = 136` (see [NOTICE](NOTICE) and the paper's Acknowledgements and Attribution section).

## Summary

This release established the classical two-color Ramsey lower bound **`R(6,8) >= 137`** on December 18, 2026 via two explicit, non-isomorphic, clean-room 136-vertex `(6,8)`-Ramsey graphs containing no red `K_6` and no blue `K_8`:

| Witness | Vertices | Red Edges | Blue Edges | Red Degrees | `\|Aut(G)\|` | Red `K_5` / `K_6` | Blue `K_7` / `K_8` | Graph6 File |
|---|---:|---:|---:|---|---:|---:|---:|---|
| **Primary (`n = 136`)** | 136 | 3,999 (43.56%) | 5,181 | 33..66 | 1 | 59,277 / **0** | 322,251 / **0** | [`witnesses/witness_n136_primary.g6`](witnesses/witness_n136_primary.g6) |
| **Alternate (`n = 136`)** | 136 | 4,006 (43.64%) | 5,174 | 32..66 | 1 | 59,352 / **0** | 314,543 / **0** | [`witnesses/witness_n136_alt.g6`](witnesses/witness_n136_alt.g6) |
| **Clean-room `n = 135`** | 135 | 3,970 (43.89%) | 5,075 | 39..65 | 1 | 60,369 / **0** | 275,130 / **0** | [`witnesses/witness_n135_cleanroom.g6`](witnesses/witness_n135_cleanroom.g6) |
| **Clause-minimized `n = 134`** | 134 | 3,991 (44.79%) | 4,920 | 48..65 | — | 59,681 / **0** | 166,997 / **0** | [`witnesses/n134_min_clauses_226678.txt`](witnesses/n134_min_clauses_226678.txt) |

- **Historical progression (`R(6,8)`):** Exoo–Tatarević (`>= 134`) → Fritz Cremer (`arXiv:2610.12122`, `>= 135`) → **`sharpbound`** (`beatarxiv` `#119`, Dec 17, 2026 15:39:37 UTC, `>= 136`) and independently **W. Mitchell** (`ramseygraphs.org` `6-8-135-1`, PR `#577`, Dec 18, 2026 03:22:02 UTC, `>= 136`) → **this work** (Dec 18, 2026, `>= 137`) → **subsequently superseded** by our 137-vertex witness (`>= 138`, `10.5281/zenodo.25435254` / `v1.1.0` `10.5281/zenodo.25657403`).
- **Revision Note (v1.1.0, December 26, 2026):** Adds explicit credit to `sharpbound` ahead of W. Mitchell for `R(6,8) >= 136`, notes supersession by `R(6,8) >= 138`, updates Figure 2(a), and replaces absolute temporary build paths with local `./build/`. All witnesses (`witnesses/`), verifiers (`verifiers/`), and C++20 search engines (`src/`) remain byte-identical to `v1.0.0`.
- **Clean-room construction:** All searches started from Cremer's public 134-vertex graph without downloading or inspecting either prior 135-vertex witness.

## Quick-Start Verification (< 5 seconds)

Verify both `n = 136` witnesses directly using this repository's standalone C++20 checker and both independent Python verifiers (plus strict `MANIFEST.sha256` check):

```bash
# 1. Verify file integrity
sha256sum -c --strict MANIFEST.sha256

# 2. Standalone zero-dependency C++20 verifier
mkdir -p build
g++ -O3 -std=c++20 -Wall -Wextra -Werror verifiers/indep_cpp_verifier.cpp -o build/indep_cpp_verifier
./build/indep_cpp_verifier witnesses/witness_n136_primary.txt 136
./build/indep_cpp_verifier witnesses/witness_n136_alt.txt 136

# 3. Independent Python verifiers (already in this repository)
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py --verify witnesses/witness_n136_primary.txt --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py --verify witnesses/witness_n136_primary.g6 --format g6 --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py --verify witnesses/witness_n136_alt.txt --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py --verify witnesses/witness_n136_alt.g6 --format g6 --s 6 --t 8 --n 136 --exact-count
```

The full Zenodo archive ([`10.5281/zenodo.25657406`](https://doi.org/10.5281/zenodo.25657406), Concept [`10.5281/zenodo.25392678`](https://doi.org/10.5281/zenodo.25392678)) additionally bundles the standalone degeneracy-ordered Python verification suite (`verify_all.py`) and the complete 34,270-graph `n = 134` catalog (`n134_catalog_34270.g6.gz`). Full audit details are in [AUDIT.md](AUDIT.md).

## Repository Layout

- [`paper/main.pdf`](paper/main.pdf) — Compiled 9-page preprint (`v1.1.0`, plus [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/figures/`](paper/figures/), and [`paper/Makefile`](paper/Makefile)).
- [`witnesses/`](witnesses/) — Adjacency matrices (`.txt`) and `graph6` (`.g6`) encodings for Primary `n = 136`, Alternate `n = 136`, Clean-room `n = 135`, and clause-minimized `n = 134`.
- [`verifiers/indep_cpp_verifier.cpp`](verifiers/indep_cpp_verifier.cpp) — Standalone zero-dependency C++20 clique verifier.
- [`src/`](src/) — C++20 search engines (`r68_diffusive_pt.cpp` and `r68_triangle_surgery.cpp`).
- [`AUDIT.md`](AUDIT.md), [`MANIFEST.sha256`](MANIFEST.sha256), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`NOTICE`](NOTICE).

## Citation

```bibtex
@misc{hamilton2026r68n136,
  author       = {Hamilton, Christopher},
  title        = {Two Explicit 136-Vertex (6,8)-Ramsey Graphs Proving R(6,8) >= 137 via Blue-Triangle Obstruction Surgery},
  year         = {2026},
  month        = dec,
  version      = {1.1.0},
  note         = {Concept DOI 10.5281/zenodo.25392678; subsequently superseded by R(6,8) >= 138 (DOI 10.5281/zenodo.25435254)},
  doi          = {10.5281/zenodo.25657406},
  url          = {https://doi.org/10.5281/zenodo.25657406}
}
```

## License

- Code (`src/`, `verifiers/`): [MIT License](LICENSE).
- Witness graphs, companion datasets, and manuscript (`witnesses/`, `paper/`, `AUDIT.md`): [CC-BY-4.0](LICENSE-DATA). See [NOTICE](NOTICE) for third-party attribution and credit.
