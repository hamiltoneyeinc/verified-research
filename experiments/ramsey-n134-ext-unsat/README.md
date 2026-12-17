# A Machine-Checked One-Vertex Non-Extendability Certificate for Cremer's 134-Vertex $R(6,8)$ Graph

**Author:** Christopher Hamilton (Independent Researcher, ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Zenodo DOI (`v1.2.0`):** [`10.5281/zenodo.25334746`](https://doi.org/10.5281/zenodo.25334746) (Concept DOI: [`10.5281/zenodo.24636965`](https://doi.org/10.5281/zenodo.24636965); previous `v1.1.0`: [`10.5281/zenodo.24755042`](https://doi.org/10.5281/zenodo.24755042))  
**Preprint PDF (9 pages, v1.2.0):** [`paper/main.pdf`](paper/main.pdf) (SHA-256 `ae0fd2e153400fb6749376d73a4adf715fa29f5ee635c1c87259b6e92c661c42`; [LaTeX source](paper/main.tex), [bibliography](paper/references.bib), [figure script](paper/make_figures.py))  
**Audit:** [AUDIT.md](AUDIT.md) | **Overview:** https://hamiltoneyeinc.github.io/posts/secp256k1-dna-minimizers-ramsey-20261128/

## Abstract

Cremer's 134-vertex coloring proves the Ramsey lower bound R(6,8) >= 135. Appending one vertex while keeping every existing edge is the most direct way to look for a coloring that would prove R(6,8) >= 136. This paper shows that the attempt fails for Cremer's graph. The possible colors of the 134 new edges are encoded as a Boolean formula with 134 variables and 312,826 clauses, one for each of the 57,919 red K_5 and 254,907 blue K_7 in the graph. CaDiCaL 3.1.0 refutes the formula with a 59.3 MB LRAT proof, and the formally verified checker cake_lpr accepts that proof. Two encoders produce the same clauses, and kissat 4.0.4 also reports the formula unsatisfiable. As a positive control, the same encoding applied to the first 133 vertices is satisfiable, and its solution decodes to a valid 134-vertex coloring. A Lean 4 package without external dependencies proves that the graph has no red K_6 and no blue K_8, and that unsatisfiability of a formula built from red K_5 and blue K_7 clauses excludes every one-vertex extension. Programs outside Lean check the link between the formula file and the Lean statement. The result concerns one fixed graph. It is not an upper bound on R(6,8), and colorings that change internal edges or use another construction remain open.

## Verification Summary

| Check | Result | Digest / Metrics |
|---|---|---|
| Input graph `controls/n134-gpt-6.1-sol.txt` | Dual-verified valid $R(6,8) \ge 135$ (`V1 == blind V2`) | `3,913` red edges, SHA-256 `8ef378ad...edfc982` |
| Positive control (`n133 -> 134`, `291,611` clauses) | Archived transcript records `kissat 4.0.4` `SAT` (`rc=10`); decoded one-vertex extension verified valid in `V1 == blind V2` | CNF SHA-256 `5b27b009...ea201e`; witness `2f9a8951...126247e` |
| Negative control (`controls/n134_planted_k6.txt`) | Rejected (`valid: false`) by both `V1` and blind `V2` | Planted red $K_6$ witness returned |
| Clause-set comparison | `verify_all.py` compares the C++ encoder against its built-in Python enumerator on `n133` (`291,611` clauses) and `n134` (`312,826` clauses: `57,919` red-$K_5$ + `254,907` blue-$K_7$); `src/encode_n134_ext_ref.py` also regenerates `n134_ext.cnf` | `n134_ext.cnf` SHA-256 `3bfc4b7c...ebb9c4fe7` (`7,631,608` bytes) |
| Formal proof check (`CaDiCaL 3.1.0` LRAT + HOL4/CakeML `cake_lpr`) | **`s VERIFIED UNSAT`**; `cake_lpr` rejects both `(n133_control.cnf, n134_ext.lrat)` and a 1-byte corrupted proof (non-ASCII corruption byte) | `n134_ext.lrat` (`59,300,872` bytes), SHA-256 `65d61425...b961636` |
| Independent second-solver cross-solve (`kissat 4.0.4`) | `n134_ext.cnf` `UNSAT` (`rc=20`); `n133_control.cnf` `SAT` (`rc=10`) with end-to-end clause-polarity check | Confirmed in `verify_all.py --kissat` |

*(The canonical `59,300,872`-byte LRAT proof `n134_ext.lrat` is archived in the companion Zenodo deposit and SHA-256 locked in `proofs/n134_ext.lrat.sha256`; binary LRAT and DRAT proofs are recorded by SHA-256 digest only.)*

## Lean 4 Kernel Verification (Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` + `Std` only, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) package in [`lean/`](lean/) formally proves 11 audited theorems recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt):
- `cremer_masks_valid`, `cremer_blue_complement`, and `cremer_red_edges_eq_3913`: exact symmetry, complementation, and red-edge count (`3,913`) of Cremer's 134-vertex graph;
- `cremer_no_red_k6`, `cremer_no_blue_k8`, and **`ramsey_6_8_gt_134`**: Cremer's 134-vertex graph contains no red $K_6$ and no blue $K_8$, proving **$R(6, 8) \ge 135$** in Lean 4's kernel via 23 independent-set color-cover certificate modules (5 red, 18 blue; 23,981 cover nodes; axioms `[propext, Classical.choice, Quot.sound]`);
- **`cremer_no_oneVertexExt_of_cnf_unsat`** (`no_oneVertexExt_of_cnf_unsat`): formal soundness linking unsatisfiability of a `(K_5, K_7)` 1-vertex extension formula to non-existence of any valid 1-vertex `(6, 8)`-Ramsey extension of Cremer's graph.

*(Note: `lean/RamseyN134Certs/Theorem.lean` is an unimported leftover file preserved from `v1.1.0`; `lean/RamseyN134Certs.lean` does not import it and no result depends on it.)*

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

## One-Command Verification

```bash
sha256sum -c --strict SHA256SUMS
python3 verify_all.py --graph-only
python3 verify_all.py --lrat /path/to/n134_ext.lrat --cake-lpr /path/to/cake_lpr --kissat /path/to/kissat
python3 paper/make_figures.py
(cd paper && SOURCE_DATE_EPOCH=1797465600 make && make clean-aux)
```

## Licensing and Attribution

- **Code, encoders, and verifiers:** MIT License ([LICENSE](LICENSE)).
- **SAT proofs, Lean 4 proofs, proof metadata, transcripts, and manuscript (`paper/main.pdf`):** CC-BY-4.0 ([LICENSE-DATA](LICENSE-DATA)).
- **Input graph attribution:** `controls/n134-gpt-6.1-sol.txt` is redistributed unmodified from Fritz Cremer (`https://github.com/fritzcremer/ramsey-lower-bounds`, `arXiv:2610.12122`) under CC-BY-4.0 (see [NOTICE](NOTICE)).

## Citation (BibTeX)

```bibtex
@software{hamilton2026ramseyn134,
  author  = {Hamilton, Christopher},
  title   = {A Machine-Checked One-Vertex Non-Extendability Certificate for Cremer's 134-Vertex R(6,8) Graph},
  year    = {2026},
  version = {1.2.0},
  doi     = {10.5281/zenodo.25334746},
  url     = {https://github.com/hamiltoneyeinc/verified-research/tree/ramsey-n134-ext-unsat-v1.2.0}
}
```
