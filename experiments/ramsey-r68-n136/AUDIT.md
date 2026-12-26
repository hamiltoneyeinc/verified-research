# Independent Verification & Audit Summary (`R(6,8) >= 137`)

**Audit Date:** December 18, 2026  
**Overall Verdict:** `PASS / APPROVED` (4 independent clique checkers + 22 negative-control rejections)

## 1. Audited Witness Artifacts

| Artifact | Vertices | Red Edges | Blue Edges | Red Deg | `|Aut(G)|` | Red $K_5$ / $K_6$ | Blue $K_7$ / $K_8$ | SHA-256 |
|---|---:|---:|---:|---|---:|---:|---:|---|
| `witnesses/witness_n136_primary.txt` | 136 | 3,999 (43.56%) | 5,181 | 33..66 | 1 | 59,277 / **0** | 322,251 / **0** | `93c232b9ada226cdf4c072fd697b6bad2e4ae9cef25c7dcae51e94f0b29f9261` |
| `witnesses/witness_n136_primary.g6` | 136 | 3,999 | 5,181 | 33..66 | 1 | 59,277 / **0** | 322,251 / **0** | `6a303ed1f2776c4791cbb51fb36508037abe8640321264d3a9587d4c60510546` |
| `witnesses/witness_n136_alt.txt` | 136 | 4,006 (43.64%) | 5,174 | 32..66 | 1 | 59,352 / **0** | 314,543 / **0** | `d7f102513153250a1287e28bc8fba13f5ec5a7b1b487d38cb3617c95579d3d46` |
| `witnesses/witness_n136_alt.g6` | 136 | 4,006 | 5,174 | 32..66 | 1 | 59,352 / **0** | 314,543 / **0** | `68cde284f18e8553a4e13e0400831404aba3e54aa326e3473f0a0c702e3eba10` |
| `witnesses/witness_n135_cleanroom.txt` | 135 | 3,970 (43.89%) | 5,075 | 39..65 | 1 | 60,369 / **0** | 275,130 / **0** | `2e6c00697891939d77b1c9b6a0df86087be0caf32cf44a4cc3044f4e274553e3` |
| `witnesses/n134_min_clauses_226678.txt` | 134 | 3,991 (44.79%) | 4,920 | 48..65 | — | 59,681 / **0** | 166,997 / **0** | `9c960a4a423143ea79876122007082f6637cb7a72240376a5fdb59f9ff35f0c0` |

## 2. Independent Verification Chain

Every `n = 136` witness (in both raw adjacency-matrix and `graph6` formats) passed four independent implementations:

1. **`ramsey_v1.py --exact-count`** (Python Tomita coloring bound + bitset recursion): `valid: true, red_count: 0, blue_count: 0` on both Primary (`0.423 s`) and Alternate (`0.418 s`).
2. **`ramsey_v2.py --exact-count`** (independent Python verifier with raw-file clique re-checking, tested on both `.txt` and `.g6`): `valid: true, structurally_valid: true, red_count: 0, blue_count: 0` on Primary (`0.186 s`) and Alternate (`0.179 s`).
3. **`verifiers/indep_cpp_verifier.cpp`** (standalone zero-dependency C++20 bitset verifier, also compiled fresh from source during audit): `VERDICT=PASS_VALID_R68` with exact `R5`/`B7` match on both witnesses.
4. **Independent degeneracy-ordered Python set enumerator** (`verifiers/verify_all.py` and independent adversarial audit): matches all clique sizes $K_1..K_6$ and $I_1..I_8$ exactly and satisfies Goodman's monochromatic triangle identity (`107,670` for Primary, `107,450` for Alternate).

## 3. Exact Clique Census (`n = 136`)

| Size | Primary Red $K_k$ | Primary Blue $I_k$ | Alternate Red $K_k$ | Alternate Blue $I_k$ |
|---:|---:|---:|---:|---:|
| 1 | 136 | 136 | 136 | 136 |
| 2 | 3,999 | 5,181 | 4,006 | 5,174 |
| 3 | 33,969 | 73,701 | 34,055 | 73,395 |
| 4 | 88,793 | 432,000 | 88,956 | 428,475 |
| 5 | 59,277 | 1,064,946 | 59,352 | 1,050,983 |
| 6 | **0** | 1,044,534 | **0** | 1,025,060 |
| 7 | — | 322,251 | — | 314,543 |
| 8 | — | **0** | — | **0** |

## 4. Negative Controls & Non-Isomorphism

- **6 planted-clique mutants** (3 red $K_6$ in core/mixed/tail; 3 blue $K_8$ in core/mixed/tail) were rejected by `ramsey_v1.py`, `ramsey_v2.py`, and `indep_cpp_verifier` (`18/18 PASS`).
- **4 adversarial controls** constructed during independent audit — including two minimal single-edge flips (`(0, 1) -> red` creating `118` red $K_6$s; `(0, 2) -> blue` creating `288` blue $K_8$s) and two planted cliques (`645` red $K_6$s; `8,704` blue $K_8$s) — were rejected with exact clique-count agreement across all four verifiers.
- **Non-isomorphism:** Primary (`3,999` red edges, red degree `33..66`) and Alternate (`4,006` red edges, red degree `32..66`) differ on `265 / 9,180` edges (`2.89%`, `10` in the `0..100` core) and have distinct edge counts and distinct canonical `nauty-labelg` encodings.
- **Clean-room provenance:** Constructed strictly from Cremer's public 134-vertex coloring (`917 / 8,911` edges modified on `{0..133}`, including `25 / 5,050` in the `0..100` core) without downloading or inspecting either prior 135-vertex witness (`sharpbound`, `beatarxiv` `#119`, December 17, 2026 15:39:37 UTC; or W. Mitchell's `6-8-135-1`, December 18, 2026 03:22:02 UTC). Because neither prior 135-vertex graph was downloaded, induced 135-vertex subgraphs of Primary and Alternate were not tested for isomorphism against them; this has no bearing on the validity of either 136-vertex witness proving $R(6, 8) \ge 137$ (subsequently superseded on December 19, 2026 by our 137-vertex witness proving $R(6, 8) \ge 138$, Zenodo `10.5281/zenodo.25435254` / `v1.1.0` `10.5281/zenodo.25657403`).

## 5. Reproducing Locally

```bash
sha256sum -c --strict MANIFEST.sha256
mkdir -p build
g++ -O3 -std=c++20 -Wall -Wextra -Werror verifiers/indep_cpp_verifier.cpp -o build/indep_cpp_verifier
./build/indep_cpp_verifier witnesses/witness_n136_primary.txt 136
./build/indep_cpp_verifier witnesses/witness_n136_alt.txt 136
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v1.py --verify witnesses/witness_n136_primary.txt --s 6 --t 8 --n 136 --exact-count
python3 ../ramsey-n134-ext-unsat/verifiers/ramsey_v2.py --verify witnesses/witness_n136_primary.g6 --format g6 --s 6 --t 8 --n 136 --exact-count
```

The standalone degeneracy-ordered Python verification suite (`verify_all.py`) is also archived in the Zenodo `v1.1.0` release [`10.5281/zenodo.25657406`](https://doi.org/10.5281/zenodo.25657406) (Concept DOI: [`10.5281/zenodo.25392678`](https://doi.org/10.5281/zenodo.25392678); supersedes `v1.0.0` `10.5281/zenodo.25392679`).
