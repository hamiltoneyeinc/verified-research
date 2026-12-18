# Audit Trail — Machine-Checked One-Vertex Non-Extendability of Cremer's 134-Vertex $`R(6,8)`$ Graph

## Verification Architecture
1. **Dual Graph Verifiers:** `verifiers/ramsey_v1.py` and blind `verifiers/ramsey_v2.py` (drafted with AI tools from two different vendors, the second without sight of the first) independently pass `--self-test`, validate Cremer's 134-vertex graph (`3,913` red edges, `0` red $`K_6`$, `0` blue $`K_8`$), validate the positive control recovered 134-vertex witness (`controls/n133_control_recovered.txt`), and reject the planted-$`K_6`$ negative control (`controls/n134_planted_k6.txt`).
2. **Independent Encoder Cross-Check (Both Controls):** `src/encode_n134_ext.cpp` and `src/encode_n134_ext_ref.py` independently enumerate all clauses for BOTH `n133_control.cnf` (`291,611` clauses: `57,509` red-$`K_5`$ + `234,102` blue-$`K_7`$, SHA-256 `5b27b00983d68f671e49803fd4919fcb538bace6ecb522a909fac8b879ea201e`) and `n134_ext.cnf` (`312,826` clauses: `57,919` red-$`K_5`$ + `254,907` blue-$`K_7`$, SHA-256 `3bfc4b7ceacf06a58b3a86789abf7bc0fc019524f43a286de8d6c3febb9c4fe7`) and match canonical clause multisets identically.
3. **Formally Verified UNSAT Checking (`cake_lpr`):** `CaDiCaL 3.1.0` (`cadical --lrat --binary=false`) proved `UNSAT` (`rc=20`), emitting the canonical `59,300,872`-byte ASCII LRAT certificate `n134_ext.lrat` (`sha256: 65d614252a72401518a60f5210c4780b45d04bf6e94fc50c10335cfd4b961636`), which HOL4/CakeML `cake_lpr` independently verified as `s VERIFIED UNSAT` (`rc=0`). `cake_lpr` rejects BOTH `(n133_control.cnf, n134_ext.lrat)` (wrong-CNF negative control) and a 1-byte corrupted copy of `n134_ext.lrat`.
4. **Independent Second-Solver Cross-Solve & Clause-Polarity Check (`kissat 4.0.4`):** `kissat 4.0.4` independently confirms `n134_ext.cnf` `UNSAT` (`rc=20`) and `n133_control.cnf` `SAT` (`rc=10`). `verify_all.py --kissat` decodes `kissat`'s one-vertex extension of the 133-vertex graph and confirms `valid=True` under both `ramsey_v1.py` and blind `ramsey_v2.py` (closing the clause-polarity trust gap end-to-end).

## Archived Proof Digests
- Input graph `controls/n134-gpt-6.1-sol.txt` (Cremer, `arXiv:2610.12122`, CC-BY-4.0): `8ef378ad4d66478c33939e438d3a64572ec2cf7d1647ae29d3568817fedfc982`
- Recovered positive control `controls/n133_control_recovered.txt`: `2f9a895126851426075b205018171d2aef503e5da665eaf9b317c13e3126247e`
- Positive control 133-variable, 291,611-clause CNF (`n133_control.cnf`): `5b27b00983d68f671e49803fd4919fcb538bace6ecb522a909fac8b879ea201e`
- Live 134-variable, 312,826-clause CNF (`n134_ext.cnf`): `3bfc4b7ceacf06a58b3a86789abf7bc0fc019524f43a286de8d6c3febb9c4fe7`
- Canonical `cake_lpr`-verified LRAT proof (`n134_ext.lrat`, `59,300,872` bytes raw / `15.6 MB` zipped, archived on Zenodo): `65d614252a72401518a60f5210c4780b45d04bf6e94fc50c10335cfd4b961636`
- Companion `drat-trim`-verified DRAT proof (`n134_ext.drat`): `09653e4bb3a435e146d9ba65aac4810c6c47a4367f0039ff1f6bcabbae8934cb`
- Companion binary LRAT check (`n134_ext.blrat`, `26,452,776` bytes, `cake_lpr` `s VERIFIED UNSAT` in `1.55 s`): `07d60bc33af918d3f03692c46a11ea03086b0da43cec857fcc64892a3c624e6c`
