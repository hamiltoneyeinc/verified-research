# Verified Research Archive

**Author:** Christopher Hamilton, O.D. (Independent Researcher)  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Overview & Write-Ups:** https://hamiltoneyeinc.github.io/

This repository collects standalone, machine-checked research artifacts — formal proofs, combinatorial and quantum-circuit certificates, deterministic clean-room verifiers, and compiled PDF manuscripts. Every experiment published here is independently verified before release and archived with its own immutable git tag and permanent Zenodo concept DOI (auto-resolving to the latest verified version).

## Published Experiments in This Archive

| Experiment | Tag | Zenodo Concept DOI | Verification Surface |
|---|---|---|---|
| [`experiments/ramsey-n134-ext-unsat/`](experiments/ramsey-n134-ext-unsat/) | `ramsey-n134-ext-unsat-v1.1.0` | [`10.5281/zenodo.24636965`](https://doi.org/10.5281/zenodo.24636965) | `cake_lpr` `s VERIFIED UNSAT` (`59.30 MB` LRAT `65d61425...`) + standalone pure Lean 4 (`v4.33.1`) CNF soundness proof + wrong-CNF & corruption rejection + `kissat 4.0.4` cross-solve/polarity check + dual encoders |
| [`experiments/qarena-world-records-2026-12/`](experiments/qarena-world-records-2026-12/) | `qarena-wr-sprint-2026-12-02-v2` | — | **112 Rank `#1` QArena records** across **44 boards** at the `2026-12-02 05:58 UTC` sprint snapshot (**107 Rank `#1` records** across **43 boards** live on [QArena](https://qarena.ai/u/christopherhamilton_r) at `2026-12-02 15:58 EST`; `0` rejections, `108` SHA-256-verified artifacts embedded, `4` large >5 MiB pinned by SHA-256 + canonical QArena URL, `CC-BY-4.0`) |

## Related Standalone Repositories

| Repository | Scope | Key Verified Artifact |
|---|---|---|
| [`erdos883-lean`](https://github.com/hamiltoneyeinc/erdos883-lean) | Erdős Problem #883 (`JSP-000734`, Parts i & ii, [PR #5661](https://github.com/TheJustinSunPrize/awards/pull/5661), review pending) | 7,048-line pure-kernel Lean 4 (`v4.33.1`, Mathlib; pinned `7309ba56`, `v1.0.0`, Apache-2.0): verbatim `FormalConjectures/883.lean` Parts (i) & (ii), `23/23` `leanchecker` passed, standard axioms only, replacing all 99 external SAT/LRAT files (Lean formalizer credit only) ([DOI `10.5281/zenodo.24760128`](https://doi.org/10.5281/zenodo.24760128)) |
| [`erdos504-lean`](https://github.com/hamiltoneyeinc/erdos504-lean) | **Partial** formalization toward Erdős Problem #504 (open-research milestone; no `JSP-000404` claim) | 6,141-line pure-kernel Lean 4 (`v4.33.1`, Mathlib; `v0.1.0`, MIT): 19 audited theorems (`10/10` `leanchecker`, standard axioms only) — all 5 classical `504.lean` theorems, full Sendov Band 1 & Band 2 upper half (`n >= 3`), complete `N <= 16`, and planar/transversal reductions on the open Band 2 lower half ([JSP #5656](https://github.com/TheJustinSunPrize/awards/issues/5656), [DOI `10.5281/zenodo.24760130`](https://doi.org/10.5281/zenodo.24760130)) |
| [`min-modulus-lean-certs`](https://github.com/hamiltoneyeinc/min-modulus-lean-certs) | Fonollosa's Conjecture 1 (`arXiv:2607.08366`, `v1.1.0`) | 9,255-line Lean 4 (`v4.33.1`, 133 audited declarations): unconditional `n <= 6`, top-layer `mlg_last`, `N >= 2^(n-1) + 2n - 2`, full reduction to middle layers, kernel-certified `Z_14/62/254` extremizers & Barriers 1/4 + exhaustive C++17 cyclic certification through `n <= 8` (`N_min(7)=124`, `N_min(8)=248`, affine rigidity) ([DOI `10.5281/zenodo.24685637`](https://doi.org/10.5281/zenodo.24685637)) |
| [`gowers-long-2inc-certs`](https://github.com/hamiltoneyeinc/gowers-long-2inc-certs) | Loh / Gowers–Long Conjecture (`arXiv:1609.08688`, `v1.1.0`) | 1,612-line Lean 4 (`v4.33.1`, 18 audited theorems, standard axioms only): 3-fold cyclic box lift + sharp `r <= 3` discharging bounds + all five barriers B1–B5 directly in Lean 4 + 300/300 `cake_lpr` UNSAT box certificates (`293` non-cubic `r >= 3, rst <= 600`, cubes `n=4..8`, sharpened `F(8) <= 21`, `(6,8,13;25)`) ([DOI `10.5281/zenodo.24685664`](https://doi.org/10.5281/zenodo.24685664)) |
| [`sat-synth-bench`](https://github.com/hamiltoneyeinc/sat-synth-bench) | Controlled SAT-encoding synthesis benchmark (`Wave 3`, `v1.0.0`) | 216 frozen calls, 0 fallbacks, 60 held-out instances under offline KVM `cake_lpr` verification (`triharness_3fam` 76.11% mean, 18/18 soundness; observed null conjunctive outcome under exact permutation test) ([DOI `10.5281/zenodo.24685681`](https://doi.org/10.5281/zenodo.24685681)) |
| [`ecdlp-secp256k1-certs`](https://github.com/hamiltoneyeinc/ecdlp-secp256k1-certs) | Low-error `secp256k1` quantum point addition (`ECDLP.ai`, `v1.0.0`) | Official `#1` `sub_mx0xvhq1_j3kq2n`: `1,306` qubits x `829,590` avg `CCX+CCZ` = `1,083,444,540` (`-7.770%`; Draw 00 `1,083,453,682`); `0/7,693,120` local shots (`2.56M` `eval_circuit` + `5.13M` dual-verifier); pristine patches + dual C++17 verifiers + Track B note ([DOI `10.5281/zenodo.24637255`](https://doi.org/10.5281/zenodo.24637255)) |
| [`dna-minimizer-certs`](https://github.com/hamiltoneyeinc/dna-minimizer-certs) | Single-strand DNA (`sigma = 4`) minimizers (`v1.1.0`) | 3 orders meeting Kille's exact forward-scheme lower bound (`gap 0`: `616`, `7,024`, `9,364`) + 2 dual-verified upper-bound witnesses (`+1`, `+17`) ([DOI `10.5281/zenodo.24637267`](https://doi.org/10.5281/zenodo.24637267)) |
| [`triangular-grid-packing-certs`](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs) | Infinite triangular-grid packing coloring (`v1.1.0`) | `[15, 21]` for `(2,3)`-packing, `[13, 18]` for `2`-quasi-packing (`212` `cake_lpr` proofs, [DOI `10.5281/zenodo.24570795`](https://doi.org/10.5281/zenodo.24570795)) |
| [`packing-c1-addendum`](https://github.com/hamiltoneyeinc/packing-c1-addendum) | Symmetry-free `B5(k=9)` proof + wrong-origin controls (`v1.2.0`) | `72/72` `cake_lpr` leaves + cover ([DOI `10.5281/zenodo.24596307`](https://doi.org/10.5281/zenodo.24596307)) |
| [`lattice-packing-bounds-r4`](https://github.com/hamiltoneyeinc/lattice-packing-bounds-r4) | Hexagonal & triangular `(d,n)`-packing bounds (`v1.1.0`) | `11` certified lower bounds in `0.06 s` `cake_lpr` ([DOI `10.5281/zenodo.24596373`](https://doi.org/10.5281/zenodo.24596373)) |
| [`qarena-circuit-certs`](https://github.com/hamiltoneyeinc/qarena-circuit-certs) | Fault-tolerant arithmetic & coherent AES-128/192/256 (`v1.0.1`) | `18/18` dual-verified circuits ([DOI `10.5281/zenodo.24595562`](https://doi.org/10.5281/zenodo.24595562)) |
| [`dna-freebarcodes-certs`](https://github.com/hamiltoneyeinc/dna-freebarcodes-certs) | Lab-constrained FREE-divergence DNA barcodes (`v1.1.0`) | `10/10` strict gains over *PNAS* 2018 ([DOI `10.5281/zenodo.24596441`](https://doi.org/10.5281/zenodo.24596441)) |
| [`zk-r1cs-auditor`](https://github.com/hamiltoneyeinc/zk-r1cs-auditor) | BN254 R1CS output-uniqueness SMT auditor (`Z0` suite, `v1.0.1`) | `3/3` synthetic catches, `0` FP ([DOI `10.5281/zenodo.24596222`](https://doi.org/10.5281/zenodo.24596222)) |

## Licensing

- **Code and verifiers:** MIT License — see [LICENSE](LICENSE) (standalone repos follow their own `LICENSE`, e.g. Apache-2.0 for `erdos883-lean`).
- **Proofs, certificates, datasets, and manuscripts:** CC-BY-4.0 — see [LICENSE-DATA](LICENSE-DATA).
