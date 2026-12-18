# An Elementary Proof That No Associative 5×5 Bimagic Square Exists Over ℚ

> **Priority & Attribution Note (Live-Verified `2026-12-14`):**  
> This theorem was **first resolved in November 2026 by Akram Younso** (*"Twenty-four rational points on a genus-29 curve from order-five bimagic squares"*, `hexagonmath.org`), who proved that the degree-28, genus-29 residual curve of centrally antisymmetric order-5 bimagic arrays has exactly 24 rational points, all yielding degenerate arrays with only three distinct entries, using a pencil of quadrics, quadratic field descents, the Mordell–Weil sieve, and elliptic Chabauty.  
>  
> **Contribution of this note:** We present an **independently derived, completely elementary ~2-page proof** reducing the exact same problem directly to a **genus-2 curve** and **three rank-0 elliptic curves `E_1, E_3, E_{15}` over `ℚ`**, resolved solely by elementary 2-isogeny descent and finite-field point counts (`F_5, F_7, F_{13}`) — requiring zero genus-29 curves, zero Chabauty, and zero Mordell–Weil sieve.  
>  
> **Origin & Audit Trail:** The core Gaussian-rational reduction (`A1–A3`) and curves `E_1, E_3` were derived by an AI tool during AI-assisted proof exploration. During our independent adversarial symbolic audit ([`verify/audit_assoc_5x5_bimagic.py`](verify/audit_assoc_5x5_bimagic.py)), we caught a genuine gap in the AI-derived square-class sieve (omission of `3 | B` and `3 | C` paired with the external factor `3`, which admits the additional twist **`E_{15}`**), sealed the gap unconditionally via elementary 2-isogeny descent (showing `d = 3` on `E'_{15}` has zero local solutions mod `81`), and verified the entire proof with a blind second-implementation script ([`verify/blind_verify_assoc_5x5.py`](verify/blind_verify_assoc_5x5.py)) with **zero discrepancies**.
>
> **Important Boundary:** This theorem rules out ONLY **associative** (centrosymmetric) `5×5` bimagic squares. **Christian Boyer's Enigma #2 (€1,000)** allows **non-associative** squares and remains **OPEN**.

---

## Theorem

**Theorem.** *There is no associative `5×5` bimagic square with 25 pairwise distinct rational entries.*

*(Equivalently, every `5×5` matrix `X ∈ M_5(ℚ)` satisfying `X_{6-i,6-j} + X_{i,j} = 2 X_{3,3}` and having equal row, column, and main-diagonal sums for both `X` and `X^{∘2}` has repeated entries.)*

---

## Proof

### 1. Centering and Exact Linear/Quadratic Elimination
Translating all entries by `-X_{3,3}` preserves bimagicness, associativity, and pairwise distinctness, setting the center to `0` and all 12 first-order line sums to `0`. Thus `X` has the skew-centrosymmetric form:
$$X = \begin{pmatrix} p_1 & x & r_1 & y & q_1 \\ z & p_2 & r_2 & q_2 & w \\ c_1 & c_2 & 0 & -c_2 & -c_1 \\ -w & -q_2 & -r_2 & -p_2 & -z \\ -q_1 & -y & -r_1 & -x & -p_1 \end{pmatrix}.$$

Let `p = (p_1, p_2)`, `q = (q_1, q_2)`, `r = (r_1, r_2)`, `c = (c_1, c_2)`. The four central lines (row 3, column 3, main diagonal, antidiagonal) have squared sums `2|c|^2, 2|r|^2, 2|p|^2, 2|q|^2`, forcing a common norm
$$|p|^2 = |q|^2 = |r|^2 = |c|^2 = N > 0$$
(as `N = 0` duplicates the center `0`), with common squared-line sum `S_2 = 2N`.

The 12 linear line sums uniquely determine `(x, y, z, w)`:
$$x + y = -p_1 - q_1 - r_1,\quad x - y = -p_2 + q_2 - c_2,$$
$$z + w = -p_2 - q_2 - r_2,\quad z - w = -p_1 + q_1 - c_1.$$

By symmetry, the remaining eight squared-line equations reduce to four equations `Q_{r0}, Q_{r1}, Q_{c0}, Q_{c1} = 0` (rows 1, 2 and columns 1, 2). Modulo the central norms `|p|^2 = |q|^2 = |r|^2 = |c|^2 = N`, we have the exact identity `Q_{r0} + Q_{r1} = Q_{c0} + Q_{c1} = x^2 + y^2 + z^2 + w^2 - N`, and `Q_{r0} + Q_{c0} - (Q_{r0} + Q_{r1}) = 2p_1^2 + 2q_1^2 + r_1^2 + c_1^2 - 3N`. Hence the full quadratic system is algebraically equivalent to:
1. `E_{tot}: x^2 + y^2 + z^2 + w^2 = N`,
2. `E_{rc}: 2p_1^2 + 2q_1^2 + r_1^2 + c_1^2 = 3N`,
3. `E_{rem}: Q_{r0} - Q_{c0} = (x^2 + y^2 + r_1^2) - (z^2 + w^2 + c_1^2) = 0`.

---

### 2. Gaussian-Rational Coordinates and Reduction to a Genus-2 Curve
Identify `(u, v) ∈ ℚ^2` with `u + iv ∈ ℚ(i)`. If `p + q = 0`, then `q_1 = -p_1`, duplicating entries `(1,5)` and `(5,5)`; if `p = q`, then `q_1 = p_1`, duplicating `(1,5)` and `(1,1)`. Thus `H := (p + q)/2 ∈ ℚ(i) \ {0}` and `k := (p - q)/(i(p + q)) ∈ ℚ \ {0}` (real because `|p| = |q|`). Setting `r = H(a + ib)` and `c = H(d + ie)` with `a, b, d, e ∈ ℚ` and `n := 1 + k^2`, the norm conditions become
$$a^2 + b^2 = d^2 + e^2 = n.$$

Substituting `(x, y, z, w)` and reducing modulo `b^2 = n - a^2, d^2 = n - e^2` transforms `E_{tot}` identically into:
$$2 |H|^2 (a + k e + 1 + k^2) = 0 \iff a + k e = -(1 + k^2).$$
Setting `t := e + k ∈ ℚ` gives an exact bijection over `ℚ`:
$$a = -1 - k t, \qquad e = t - k.$$
If `t = 0`, then `a = -1, e = -k`, so `b^2 = n - 1 = k^2`, forcing `r = H(-1 ± ik) ∈ {-p, -q}` and hence a duplicate entry (`r_1 = -p_1` or `-q_1`). Thus `t ≠ 0`.

Writing `H = H_1 + i H_2` (`H_1, H_2 ∈ ℚ` not both `0`), reducing `E_{rc}` and `E_{rem}` modulo `b^2 = n - a^2, d^2 = n - e^2` yields two harmonic quadratic forms in `(H_1, H_2)`:
$$E_{rc} = (H_1^2 - H_2^2) L + 2 H_1 H_2 (b(kt+1) + d(k-t)) = 0,$$
$$E_{rem} = (H_1^2 - H_2^2)(2 n t^2) + 2 H_1 H_2 (2 t (k b + d)) = 0,$$
where `L := (1 - k^2)(3 - t^2) + 4 k t`. *(Exact SymPy check in `audit_assoc_5x5_bimagic.py`.)*

Since `H_1^2 - H_2^2` and `2 H_1 H_2` cannot both vanish for `H ≠ 0`, their `2 × 2` determinant must vanish:
$$4 t \big[ (k L + n t a) b + (L + n t e) d \big] = 0.$$
Since `t ≠ 0`, isolating `b` and `d`, squaring, and substituting `b^2 = n - a^2, d^2 = n - e^2` produces the polynomial equation `P(k, t) = 0`:
$$(k L + n t a)^2 (n - a^2) - (L + n t e)^2 (n - e^2) = 0.$$
- **Edge case `k = ±1`:** Direct substitution yields `P(1, t) = -32 t^3` and `P(-1, t) = +32 t^3`, neither of which vanishes for `t ≠ 0`. Thus `k ≠ ±1`.
- **Generic case (`k ≠ 0, ±1`, `t ≠ 0`):** Setting `s := (k - k^{-1})/t ∈ ℚ \ {0}`, `P(k, t)` factors identically as
$$P(k, t) = (1 + k^2) k^3 t^3 \big[ (s - 2)(3s - 4)(3s - 2) - s (9s^2 - 16s + 12) t^2 \big] = 0.$$
Putting `u := 3s/2 - 1 ∈ ℚ \ {-1}` gives
$$t^2 = \frac{3 u (u - 1)(u - 2)}{(u + 1)(3u^2 - 2u + 4)}.$$
Note `3u^2 - 2u + 4 > 0` for all `u ∈ ℝ` (discriminant `-44 < 0`). Clearing denominators, any nondegenerate solution yields a rational point with `t ≠ 0` on the genus-2 curve
$$C: \quad Y^2 = 3 (u + 1) u (u - 1)(u - 2)(3u^2 - 2u + 4).$$

---

### 3. Complete Square-Class Sieve (Patched to Include `3 | B` and `3 | C`)
Write `u = m/n` in lowest terms with `m > 0, n ∈ ℤ \ {0}, gcd(m, n) = 1`. Define
$$A = m + n, \quad B = m, \quad C = m - n, \quad D = m - 2n, \quad J = 3m^2 - 2mn + 4n^2 > 0.$$
Then `3 A B C D J = □` with `A, B, C, D ≠ 0`. Checking the five intervals of `u ∈ ℝ`: `t^2 > 0` holds precisely when `u > 2`, `u < -1`, or `0 < u < 1`. Under `m > 0`, both `u > 2` (`m > 2n > 0`) and `u < -1` (`n < 0, m > -n`) have `A, B, C, D > 0`; while `0 < u < 1` (`0 < m < n`) has `A, B > 0` and `C, D < 0`.

Computing pairwise resultants over `ℤ[m, n]` with `gcd(m, n) = 1`:
- `gcd(A, B) = gcd(B, C) = gcd(C, D) = 1`, `gcd(A, C) | 2`, `gcd(B, D) | 2`, `gcd(A, D) | 3`,
- `gcd(A, J) | 9`, `gcd(B, J) | 4`, `gcd(C, J) | 5`, `gcd(D, J) | 12`.

Because of the **external factor `3`**, the prime `3` can also divide the square-free part of `B` or `C` (not merely `A, D, J`)! Thus the square-free parts `([A], [B], [|C|], [|D|], [J])` lie in:
$$[A], [B], [|D|] \in \{1, 2, 3, 6\}, \qquad [|C|], [J] \in \{1, 2, 3, 5, 6, 10, 15, 30\}$$
with `5 | [|C|] ⇔ 5 | [J]` and `3 · [A][B][|C|][|D|][J] = □`.

Exhaustive local solubility checking over all primitive pairs `(m, n)` modulo `16, 9, 25` (re-verified modulo `32, 27, 25`) eliminates every tuple except **exactly five**:

| Sign pattern (`C, D`) | Square-class tuple `([A], [B], [|C|], [|D|], [J])` | Product `D_E = sqfree([A][B][\|C\|][\|D\|])` |
|---|---|---:|
| `+ , +` | `(1, 1, 1, 1, 3)` | **`1`** |
| `+ , +` | `(2, 1, 2, 3, 1)` | **`3`** |
| `+ , +` | `(3, 2, 1, 6, 3)` | **`1`** |
| `- , -` | `(1, 6, 1, 2, 1)` *(caught by patch: `3 \| B`)* | **`3`** |
| `- , -` | `(2, 1, 30, 1, 5)` *(caught by patch: `3 \| C`)* | **`15`** |

In both sign patterns, `A B C D > 0`, so every surviving tuple forces a rational point on one of the three quartic curves
$$v^2 = D \cdot u (u + 1)(u - 1)(u - 2), \qquad D \in \{1, 3, 15\}.$$

---

### 4. Elementary 2-Isogeny Descent and Torsion Pullback on `E_1, E_3, E_{15}`
For each `D ∈ {1, 3, 15}`, the birational map `X = 2D/u, Y = 2Dv/u^2` transforms `v^2 = D u(u+1)(u-1)(u-2)` into the elliptic curve
$$E_D: \quad Y^2 = (X - D)(X - 2D)(X + 2D).$$
Shifting `x = X - 2D` gives the 2-isogeny pair:
$$E_D: \quad y^2 = x(x^2 + 5D x + 4D^2), \qquad E'_D: \quad y^2 = x(x^2 - 10D x + 9D^2).$$
For a curve `y^2 = x(x^2 + Ax + B)`, the image of the 2-isogeny descent homomorphism lies inside the set of square-free divisors `d | B` (positive or negative) for which the homogeneous space `N^2 = d U^4 + A U^2 V^2 + (B/d) V^4` has nontrivial solutions over `ℝ` and every `ℚ_p`. Checking over `ℝ` and modulo `{32, 81, 25}` leaves:

| Twist `D` | Locally soluble `d` on `E_D` (`|α|`) | Locally soluble `d` on `E'_D` (`|α'|`) | Rank bound `2^r ≤ |α||α'|/4` | Good-reduction `#E_D(𝔽_p)` | Exact `E_D(ℚ)` |
|---:|---|---|---:|---|---|
| **`1`** | `{-2, -1, 1, 2}` (`4`) | `{1}` (`1`) | `2^r ≤ 1 ⇒ r = 0` | `#E_1(𝔽_5) = 8` | `ℤ/4 × ℤ/2` (`8` pts) |
| **`3`** | `{-3, 1}` (`2`) | `{1, 3}` (`2`) | `2^r ≤ 1 ⇒ r = 0` | `#E_3(𝔽_5) = 4` | `ℤ/2 × ℤ/2` (`4` pts) |
| **`15`** | `{-15, 1}` (`2`) | `{1, 15}` (`2`; `d=3` fails mod `81`!) | `2^r ≤ 1 ⇒ r = 0` | `gcd(#E_{15}(𝔽_7)=8, #E_{15}(𝔽_{13})=12) = 4` | `ℤ/2 × ℤ/2` (`4` pts) |

*(Every rank and torsion group independently matched PARI/GP `ellrank` = `[0,0,0,[]]` and `elltors`!)*

Pulling back all `8 + 4 + 4 = 16` rational points via `u = 2D/X`:
- `O_∞ ↦ u = 0` (`t = 0`, excluded);
- `(D, 0) ↦ u = 2` (`t = 0`, excluded);
- `(2D, 0) ↦ u = 1` (`t = 0`, excluded);
- `(-2D, 0) ↦ u = -1` (vanishing denominator `k = ±1`, excluded above);
- `(0, ±2)` on `E_1 ↦ u = ∞` (`s = ∞`, forcing `k = 0` or `t = 0`, excluded);
- `(4, ±6)` on `E_1 ↦ u = 1/2`, giving `t^2 = 3(1/2)(-1/2)(-3/2) / [(3/2)(15/4)] = 1/5`, which is **not a square in `ℚ`**.

No nondegenerate rational point exists. **Q.E.D.** ∎
