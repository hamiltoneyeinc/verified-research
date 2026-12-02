# Machine-Checked One-Vertex Non-Extendability of Cremer's 134-Vertex $`R(6,8)`$ Graph

**Author:** Christopher Hamilton, O.D. (Independent Researcher)  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Technical Note:** [paper/main.pdf](paper/main.pdf) | **Audit:** [AUDIT.md](AUDIT.md) | **Overview:** https://hamiltoneyeinc.github.io/

A `cake_lpr`-verified (`s VERIFIED UNSAT`) LRAT certificate plus independent `kissat 4.0.4` cross-solve proving that Fritz Cremer's 134-vertex $`(K_6, K_8)`$-free graph (`R6_8/n134-gpt-6.1-sol.txt`, `arXiv:2610.12122`, `3,913` red edges, `CC-BY-4.0`) admits **no one-vertex extension** preserving its existing $`\binom{134}{2}`$ edges without creating a red $`K_6`$ or a blue $`K_8`$.

**Strict scope:** This is a fixed-edge non-extendability theorem on Cremer's specific 134-vertex graph, **not** an upper bound on $`R(6,8)`$. Multi-edge surgery or independent 135-vertex constructions remain open.

## Verification Summary

| Check | Result | Digest / Metrics |
|---|---|---|
| Input graph `controls/n134-gpt-6.1-sol.txt` | Dual-verified valid $`R(6,8) \ge 135`$ (`V1 == blind V2`) | `3,913` red edges, SHA-256 `8ef378ad...edfc982` |
| Positive control (`n133 -> 134`, `291,611` clauses) | `CaDiCaL` `SAT` (`1.27 s`) and `kissat 4.0.4` `SAT` (`rc=10`); decoded `kissat` one-vertex extension of the 133-vertex graph verified valid in `V1 == blind V2` | CNF SHA-256 `5b27b009...ea201e`; witness `2f9a8951...126247e` |
| Negative control (`controls/n134_planted_k6.txt`) | Rejected (`valid: false`) by both `V1` and blind `V2` | Planted red $`K_6`$ witness returned |
| Clause-set independence (C++ vs Python encoders) | Exact canonical multiset equality on BOTH `n133` (`291,611` clauses) and `n134` (`312,826` clauses: `57,919` red-$`K_5`$ + `254,907` blue-$`K_7`$) | `n134_ext.cnf` SHA-256 `3bfc4b7c...ebb9c4fe7` |
| Formal proof check (`CaDiCaL 3.1.0` LRAT + HOL4/CakeML `cake_lpr`) | **`s VERIFIED UNSAT`**; `cake_lpr` rejects BOTH `(n133_control.cnf, n134_ext.lrat)` and a 1-byte corrupted LRAT proof | `n134_ext.lrat` (`59,300,872` bytes), SHA-256 `65d61425...b961636` |
| Independent second-solver cross-solve (`kissat 4.0.4`) | `n134_ext.cnf` `UNSAT` (`rc=20`); `n133_control.cnf` `SAT` (`rc=10`) with end-to-end clause-polarity check | Confirmed in `verify_all.py --kissat` |

*(The canonical `59.30 MB` LRAT proof `n134_ext.lrat` — `15.6 MB` compressed — is archived in the companion Zenodo deposit and SHA-256 locked in `proofs/n134_ext.lrat.sha256`.)*

## Lean 4 Kernel Verification (`v1.1.0`, Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` + `Std` only — zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) package in [`lean/`](lean/) formally proves:
- `cremer_masks_valid`, `cremer_blue_complement`, and `cremer_red_edges_eq_3913`: exact symmetry, complementation, and red-edge count (`3,913`) of Cremer's 134-vertex graph;
- `cremer_no_red_k6`, `cremer_no_blue_k8`, and **`ramsey_6_8_gt_134`**: Cremer's 134-vertex graph contains no red $K_6$ and no blue $K_8$, formally certifying **$R(6, 8) \ge 135$** directly in Lean 4's kernel via verified independent-set color-cover certificates (`CliqueCert.checkBranchChunk_sound` across 5 red and 18 blue cover modules, building in ~13 seconds);
- **`cremer_no_oneVertexExt_of_cnf_unsat`** (`no_oneVertexExt_of_cnf_unsat`): formal soundness linking UNSAT of the `(K_5, K_7)` 1-vertex extension CNF (`n134_ext.cnf`, certified by `cake_lpr` on `n134_ext.lrat`) to non-existence of any valid 1-vertex `(6, 8)`-Ramsey extension of Cremer's graph.

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

Full axiom output across all 11 audited theorems is recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt).

## One-Command Verification

```bash
sha256sum -c --strict SHA256SUMS
python3 verify_all.py --lrat /path/to/n134_ext.lrat --cake-lpr /path/to/cake_lpr --kissat /path/to/kissat
# Or graph + dual-encoder checks only (explicitly skipping LRAT proof replay):
python3 verify_all.py --graph-only
```

## Licensing and Attribution

- **Encoders and verifiers:** MIT License ([LICENSE](LICENSE)).
- **Proof metadata, transcripts, and technical note (`paper/main.pdf`):** CC-BY-4.0 ([LICENSE-DATA](LICENSE-DATA)).
- **Input graph attribution:** `controls/n134-gpt-6.1-sol.txt` is redistributed unmodified from Fritz Cremer (`https://github.com/fritzcremer/ramsey-lower-bounds`, `arXiv:2610.12122`) under CC-BY-4.0 (see [NOTICE](NOTICE)).

## Citation (BibTeX)

```bibtex
@software{hamilton2026ramseyn134,
  author  = {Hamilton, Christopher},
  title   = {Machine-Checked One-Vertex Non-Extendability Certificate for Cremer's 134-Vertex R(6,8) Graph},
  year    = {2026},
  version = {1.1.0},
  url     = {https://github.com/hamiltoneyeinc/verified-research/tree/ramsey-n134-ext-unsat-v1.1.0}
}
```
