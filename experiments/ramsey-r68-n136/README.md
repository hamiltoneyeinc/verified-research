# Two Explicit 136-Vertex (6,8)-Ramsey Graphs Proving $R(6,8) \ge 137$

[![License: MIT (Code)](https://img.shields.io/badge/Code_License-MIT-blue.svg)](LICENSE)
[![License: CC BY 4.0 (Data & Paper)](https://img.shields.io/badge/Data_%26_Paper-CC_BY_4.0-lightgrey.svg)](LICENSE-DATA)
[![Zenodo DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25392679-0071BC.svg)](https://doi.org/10.5281/zenodo.25392679)
[![Preprint PDF](https://img.shields.io/badge/Preprint-paper%2Fmain.pdf-0071BC.svg)](paper/main.pdf)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--5367--8615-A6CE39.svg)](https://orcid.org/0009-0007-5367-8615)

**Author:** Christopher Hamilton (Independent Researcher, ORCID `0009-0007-5367-8615`)  
**Acknowledgement & Partial Credit:** Prof. Brendan D. McKay (Australian National University), for December 18, 2026 search-strategy advice that guided the search pipeline from `n = 134` to `n = 136` (see [NOTICE](NOTICE) and the paper's Acknowledgements and Attribution section).

## Summary

This release establishes the new classical two-color Ramsey lower bound **$R(6,8) \ge 137$** via two explicit, non-isomorphic, clean-room 136-vertex $(6,8)$-Ramsey graphs containing no red $K_6$ and no blue $K_8$:

| Witness | Vertices | Red Edges | Blue Edges | Red Degrees | `\|Aut(G)\|` | Red $K_5$ / $K_6$ | Blue $K_7$ / $K_8$ | Graph6 File |
|---|---:|---:|---:|---|---:|---:|---:|---|
| **Primary (`n = 136`)** | 136 | 3,999 (43.56%) | 5,181 | 33..66 | 1 | 59,277 / **0** | 322,251 / **0** | [`witnesses/witness_n136_primary.g6`](witnesses/witness_n136_primary.g6) |
| **Alternate (`n = 136`)** | 136 | 4,006 (43.64%) | 5,174 | 32..66 | 1 | 59,352 / **0** | 314,543 / **0** | [`witnesses/witness_n136_alt.g6`](witnesses/witness_n136_alt.g6) |
| **Clean-room `n = 135`** | 135 | 3,970 (43.89%) | 5,075 | 39..65 | 1 | 60,369 / **0** | 275,130 / **0** | [`witnesses/witness_n135_cleanroom.g6`](witnesses/witness_n135_cleanroom.g6) |
| **Clause-minimized `n = 134`** | 134 | 3,991 (44.79%) | 4,920 | 48..65 | — | 59,681 / **0** | 166,997 / **0** | [`witnesses/n134_min_clauses_226678.txt`](witnesses/n134_min_clauses_226678.txt) |

- **Improvement:** `+2` vertices over Fritz Cremer's 134-vertex coloring (`arXiv:2610.12122`, $R(6,8) \ge 135$) and `+1` vertex over W. Mitchell's independently submitted 135-vertex coloring (`ramseygraphs.org` `6-8-135-1`, $R(6,8) \ge 136$).
- **Clean-room construction:** All searches started from Cremer's public 134-vertex graph without downloading or inspecting Mitchell's 135-vertex witness.
- **Key mechanism:** Following Prof. Brendan D. McKay's advice, we first enumerated `34,270` pairwise non-isomorphic `n = 134` graphs (`nauty`-deduplicated) and dropped formal UNSAT logging during search. Core-breaking local surgery (`src/r68_diffusive_pt.cpp`) solved `n = 135` (`1` core flip vs Paley(101)), and diagnosing the `n = 136` barrier revealed an exact $R(3,6) = 18$ obstruction across 256 overlapping 18-vertex tail subsets. Permanent-lock blue-triangle obstruction surgery (`src/r68_triangle_surgery.cpp`) dissolved all 1,170 shared core blue $K_5$s on `(110, 115, 126)` and broke straight to `E = 0` in two distinct basins (`265` edges apart, `25` core flips vs Paley(101)).

## Quick-Start Verification (< 5 seconds)

Verify both `n = 136` witnesses directly using this repository's standalone C++20 checker and both independent Python verifiers (plus strict `MANIFEST.sha256` check):

```bash
# 1. Verify file integrity
sha256sum -c --strict MANIFEST.sha256

# 2. Standalone zero-dependency C++20 verifier
g++ -O3 -std=c++20 -Wall -Wextra -Werror verifiers/indep_cpp_verifier.cpp -o /tmp/indep_cpp_verifier
/tmp/indep_cpp_verifier witnesses/witness_n136_primary.txt 136
/tmp/indep_cpp_verifier witnesses/witness_n136_alt.txt 136

# 3. Independent Python verifiers (already in this repository)
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py --verify witnesses/witness_n136_primary.txt --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py --verify witnesses/witness_n136_primary.g6 --format g6 --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py --verify witnesses/witness_n136_alt.txt --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py --verify witnesses/witness_n136_alt.g6 --format g6 --s 6 --t 8 --n 136 --exact-count
```

The full Zenodo archive ([`10.5281/zenodo.25392679`](https://doi.org/10.5281/zenodo.25392679)) additionally bundles the standalone degeneracy-ordered Python verification suite (`verify_all.py`), figure generator (`make_figures.py`), and the complete 34,270-graph `n = 134` catalog (`n134_catalog_34270.g6.gz`). Full audit details are in [AUDIT.md](AUDIT.md).

## Repository Layout

- [`paper/main.pdf`](paper/main.pdf) — Compiled 9-page preprint (plus [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/figures/`](paper/figures/), and [`paper/Makefile`](paper/Makefile)).
- [`witnesses/`](witnesses/) — Adjacency matrices (`.txt`) and `graph6` (`.g6`) encodings for Primary `n = 136`, Alternate `n = 136`, Clean-room `n = 135`, and clause-minimized `n = 134`.
- [`verifiers/indep_cpp_verifier.cpp`](verifiers/indep_cpp_verifier.cpp) — Standalone zero-dependency C++20 clique verifier (complements [`../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py`](../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py) and [`ramsey_v2.py`](../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py)).
- [`src/`](src/) — C++20 search engines (`r68_diffusive_pt.cpp` and `r68_triangle_surgery.cpp`).
- [`AUDIT.md`](AUDIT.md), [`MANIFEST.sha256`](MANIFEST.sha256), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`NOTICE`](NOTICE).

## Citation

```bibtex
@misc{hamilton2026r68n136,
  author       = {Hamilton, Christopher},
  title        = {Two Explicit 136-Vertex (6,8)-Ramsey Graphs Proving $R(6,8) \ge 137$ via Blue-Triangle Obstruction Surgery},
  year         = {2026},
  month        = dec,
  note         = {Preprint v1.0.0, with grateful acknowledgement to Brendan D. McKay for search-strategy advice; repository at https://github.com/hamiltoneyeinc/verified-research},
  doi          = {10.5281/zenodo.25392679},
  url          = {https://doi.org/10.5281/zenodo.25392679}
}
```

## License

- Code (`src/`, `verifiers/`): [MIT License](LICENSE).
- Witness graphs, companion datasets, and manuscript (`witnesses/`, `paper/`, `AUDIT.md`): [CC-BY-4.0](LICENSE-DATA). See [NOTICE](NOTICE) for third-party attribution and credit.
