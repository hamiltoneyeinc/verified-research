# Elementary Proof That No Associative 5×5 Bimagic Square Exists Over ℚ

**Author:** Christopher Hamilton, O.D. ([ORCID `0009-0007-5367-8615`](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)  
**Date:** December 14, 2026  
**Licenses:** Code (`verify/*.py`): MIT; Proof (`proof_assoc_5x5_bimagic_elementary.md`): CC-BY-4.0.

> **Priority & Attribution Notice:** This theorem was **first proved in November 2026 by Akram Younso** (*"Twenty-four rational points on a genus-29 curve from order-five bimagic squares"*, `hexagonmath.org`) using a degree-28, genus-29 residual curve, pencil of quadrics, quadratic field descents, the Mordell–Weil sieve, and elliptic Chabauty. **Zero first-priority claim is made here.**
>
> **Contribution:** This archive provides an independently derived, self-contained ~2-page elementary proof reducing the same problem directly to a genus-2 curve and three rank-0 elliptic curves $E_1, E_3, E_{15}$ over $\mathbb{Q}$, resolved solely by elementary 2-isogeny descent and finite-field point counts ($\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{13}$), together with two independent symbolic/modular Python verifiers (`0` discrepancies).
>
> **Scope Boundary:** This theorem excludes only **associative** (centrosymmetric) $5\times 5$ bimagic squares over $\mathbb{Q}$. Christian Boyer's Enigma #2 (general non-associative $5\times 5$ bimagic squares of distinct positive integers) remains **open**.

## Files

- [`proof_assoc_5x5_bimagic_elementary.md`](proof_assoc_5x5_bimagic_elementary.md): Complete ~2-page elementary proof (including the patched $3 \mid B, 3 \mid C \Rightarrow E_{15}$ square-class sieve and mod-81 obstruction).
- [`verify/audit_assoc_5x5_bimagic.py`](verify/audit_assoc_5x5_bimagic.py): Primary symbolic (`SymPy`) elimination, resultant, local square-class sieve, and 2-isogeny descent verifier.
- [`verify/blind_verify_assoc_5x5.py`](verify/blind_verify_assoc_5x5.py): Independent second-implementation verifier (with positive/negative magic-square controls via `verify/verify_boyer.py`).
- [`verify/seal_e15.py`](verify/seal_e15.py): Focused local-obstruction check proving $d = 3$ on $E'_{15}$ has zero primitive solutions modulo 81.

## Reproduce

```bash
python3 verify/audit_assoc_5x5_bimagic.py
python3 verify/blind_verify_assoc_5x5.py
python3 verify/seal_e15.py
```
