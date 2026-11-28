# Verified Research Archive

**Author:** Christopher Hamilton, O.D. (Independent Researcher)  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Overview & Write-Ups:** https://hamiltoneyeinc.github.io/

This repository collects standalone, machine-checked research artifacts — formal proofs, combinatorial and quantum-circuit certificates, deterministic clean-room verifiers, and compiled PDF manuscripts. Every experiment published here is independently verified before release and archived with its own immutable git tag and permanent Zenodo DOI.

## Repository Layout

Each published experiment lives in its own self-contained directory under `experiments/<slug>/`:

```text
experiments/
  <slug>/
    README.md          # Summary, exact claims, BibTeX, Zenodo DOI, and replay commands
    CITATION.cff       # Per-experiment citation metadata
    SHA256SUMS         # Strict SHA-256 checksums for all experiment deliverables
    paper/
      main.pdf         # Compiled manuscript
      main.tex         # LaTeX source
    proofs/            # Formal proofs, certificates, or witnesses
    verify_all.sh      # One-command deterministic verification script (or verify_all.py)
```

- **Tagging convention:** Each release is tagged `<slug>-v<major>.<minor>.<patch>` (for example, `<slug>-v1.0.0`). Existing tags cited by a Zenodo DOI are never moved.
- **Archival DOIs:** Every experiment is deposited separately on Zenodo so it receives its own permanent DataCite DOI and citable ZIP archive.

## Verification Standard

No unverified, partial, or speculative claims are published here. Every experiment directory includes:

1. Exact machine-checked certificates or formal proof files checked by independent verifiers (e.g., Lean 4 kernel, `cake_lpr` / LRAT proof checkers, or clean-room deterministic verifiers).
2. Adversarial / negative controls where applicable.
3. Strict file integrity manifests verified via:

```bash
sha256sum -c --strict SHA256SUMS
```

## Published Experiments

*New verified experiments will be indexed below alongside their release tags, Zenodo DOIs, and technical write-ups on https://hamiltoneyeinc.github.io/.*

| Experiment | Tag | Zenodo DOI | Verification Surface |
|---|---|---|---|
| *(Initial archive scaffold — ready for first deposit)* | — | — | — |

## Related Standalone Repositories

Earlier standalone releases remain available in their original repositories:

- [`triangular-grid-packing-certs`](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs)
- [`qarena-circuit-certs`](https://github.com/hamiltoneyeinc/qarena-circuit-certs)
- [`dna-freebarcodes-certs`](https://github.com/hamiltoneyeinc/dna-freebarcodes-certs)
- [`lattice-packing-bounds-r4`](https://github.com/hamiltoneyeinc/lattice-packing-bounds-r4)
- [`packing-c1-addendum`](https://github.com/hamiltoneyeinc/packing-c1-addendum)
- [`zk-r1cs-auditor`](https://github.com/hamiltoneyeinc/zk-r1cs-auditor)

## Licensing

- **Code and verifiers:** MIT License — see [LICENSE](LICENSE).
- **Proofs, certificates, datasets, and manuscripts:** CC-BY-4.0 — see [LICENSE-DATA](LICENSE-DATA).
