# Verified Research Archive

**Author:** Christopher Hamilton, O.D. (Independent Researcher)  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Overview & Write-Ups:** https://hamiltoneyeinc.github.io/

This repository collects standalone, machine-checked research artifacts — formal proofs, combinatorial and quantum-circuit certificates, deterministic clean-room verifiers, and compiled PDF manuscripts. Every experiment published here is independently verified before release and archived with its own immutable git tag and permanent Zenodo DOI.

## Published Experiments in This Archive

| Experiment | Tag | Zenodo DOI | Verification Surface |
|---|---|---|---|
| [`experiments/ramsey-n134-ext-unsat/`](experiments/ramsey-n134-ext-unsat/) | `ramsey-n134-ext-unsat-v1.0.0` | [`10.5281/zenodo.24636966`](https://doi.org/10.5281/zenodo.24636966) | `cake_lpr` `s VERIFIED UNSAT` (`59.30 MB` LRAT `65d61425...`) + wrong-CNF & corruption rejection + `kissat 4.0.4` cross-solve/polarity check + dual encoders |
| [`experiments/qarena-world-records-2026-12/`](experiments/qarena-world-records-2026-12/) | `qarena-wr-sprint-2026-12-02-v2` | — | **112 live Rank `#1` QArena world records** across **44 boards** (`0` rejections, `108` SHA-256-verified artifacts embedded, `4` large >5 MiB pinned by SHA-256 + canonical QArena URL, `CC-BY-4.0`) |

## Related Standalone Repositories

| Repository | Scope | Key Verified Artifact |
|---|---|---|
| [`min-modulus-lean-certs`](https://github.com/hamiltoneyeinc/min-modulus-lean-certs) | Fonollosa's Conjecture 1 (`arXiv:2607.08366`) | 8,830-line Lean 4 (`v4.33.1`, 15 audited theorems): unconditional `n <= 6`, top-layer `mlg_last`, `N >= 2^(n-1) + 2n - 2`, full reduction to middle layers + exhaustive C++17 cyclic certification through `n <= 8` (`N_min(7)=124`, `N_min(8)=248`, affine rigidity), `Z_14/62/254` extremizers, and 4 barriers ([DOI `10.5281/zenodo.24685638`](https://doi.org/10.5281/zenodo.24685638)) |
| [`gowers-long-2inc-certs`](https://github.com/hamiltoneyeinc/gowers-long-2inc-certs) | Loh / Gowers–Long Conjecture (`arXiv:1609.08688`) | 1,069-line Lean 4 (`v4.33.1`, 7 audited theorems): 3-fold cyclic box lift + sharp `r <= 3` discharging bounds + 300/300 `cake_lpr` UNSAT box certificates (`293` non-cubic `r >= 3, rst <= 600`, cubes `n=4..8`, sharpened `F(8) <= 21`, `(6,8,13;25)`) + 5 verified barriers ([DOI `10.5281/zenodo.24685665`](https://doi.org/10.5281/zenodo.24685665)) |
| [`sat-synth-bench`](https://github.com/hamiltoneyeinc/sat-synth-bench) | Controlled SAT-encoding synthesis benchmark (`Wave 3`) | 216 frozen calls, 0 fallbacks, 60 held-out instances under offline KVM `cake_lpr` verification (`triharness_3fam` 76.11% mean, 18/18 soundness; observed null conjunctive outcome under exact permutation test) ([DOI `10.5281/zenodo.24685682`](https://doi.org/10.5281/zenodo.24685682)) |
| [`ecdlp-secp256k1-certs`](https://github.com/hamiltoneyeinc/ecdlp-secp256k1-certs) | Low-error `secp256k1` quantum point addition (`ECDLP.ai`) | Official `#1` `sub_mx0xvhq1_j3kq2n`: `1,306` qubits x `829,590` avg `CCX+CCZ` = `1,083,444,540` (`-7.770%`; Draw 00 `1,083,453,682`); `0/7,693,120` local shots (`2.56M` `eval_circuit` + `5.13M` dual-verifier); pristine patches + dual C++17 verifiers + Track B note ([DOI `10.5281/zenodo.24637256`](https://doi.org/10.5281/zenodo.24637256)) |
| [`dna-minimizer-certs`](https://github.com/hamiltoneyeinc/dna-minimizer-certs) | Single-strand DNA (`sigma = 4`) minimizers | 3 orders meeting Kille's exact forward-scheme lower bound (`gap 0`: `616`, `7,024`, `9,364`) + 2 dual-verified upper-bound witnesses (`+1`, `+17`) ([DOI `10.5281/zenodo.24637268`](https://doi.org/10.5281/zenodo.24637268)) |
| [`triangular-grid-packing-certs`](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs) | Infinite triangular-grid packing coloring | `[15, 21]` for `(2,3)`-packing, `[13, 18]` for `2`-quasi-packing (`212` `cake_lpr` proofs, DOI `10.5281/zenodo.24570796`) |
| [`packing-c1-addendum`](https://github.com/hamiltoneyeinc/packing-c1-addendum) | Symmetry-free `B5(k=9)` proof + wrong-origin controls | `72/72` `cake_lpr` leaves + cover (DOI `10.5281/zenodo.24598982`) |
| [`lattice-packing-bounds-r4`](https://github.com/hamiltoneyeinc/lattice-packing-bounds-r4) | Hexagonal & triangular `(d,n)`-packing bounds | `11` certified lower bounds in `0.06 s` `cake_lpr` (DOI `10.5281/zenodo.24598975`) |
| [`qarena-circuit-certs`](https://github.com/hamiltoneyeinc/qarena-circuit-certs) | Fault-tolerant arithmetic & coherent AES-128/192/256 | `18/18` dual-verified circuits (DOI `10.5281/zenodo.24598971`) |
| [`dna-freebarcodes-certs`](https://github.com/hamiltoneyeinc/dna-freebarcodes-certs) | Lab-constrained FREE-divergence DNA barcodes | `10/10` strict gains over *PNAS* 2018 (DOI `10.5281/zenodo.24598974`) |
| [`zk-r1cs-auditor`](https://github.com/hamiltoneyeinc/zk-r1cs-auditor) | BN254 R1CS output-uniqueness SMT auditor (`Z0` suite) | `3/3` synthetic catches, `0` FP (DOI `10.5281/zenodo.24598985`) |

## Licensing

- **Code and verifiers:** MIT License — see [LICENSE](LICENSE).
- **Proofs, certificates, datasets, and manuscripts:** CC-BY-4.0 — see [LICENSE-DATA](LICENSE-DATA).
