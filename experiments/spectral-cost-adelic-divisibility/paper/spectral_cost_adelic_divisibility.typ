// Publication-ready mathematical manuscript in Typst 0.15.1
// Title: The Spectral Cost of Adelic Divisibility

#set document(
  title: "The Spectral Cost of Adelic Divisibility: Sharp Variational Trade-Offs Between Factorial-Ratio Complexity and Zeros of the Riemann Zeta Function",
  author: "Christopher Hamilton",
)

#set page(
  paper: "us-letter",
  margin: (top: 1.0in, bottom: 1.0in, left: 1.0in, right: 1.0in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: luma(90), style: "italic")
      if calc.even(counter(page).get().first()) {
        align(left)[C. Hamilton]
      } else {
        align(right)[The Spectral Cost of Adelic Divisibility]
      }
    }
  },
)

#set text(
  font: "Latin Modern Roman",
  size: 10.5pt,
  lang: "en",
)
#show math.equation: set text(font: "Latin Modern Math", size: 10.5pt)
#set math.equation(numbering: "(1)")
#show math.equation: it => {
  if it.block and not it.has("label") and it.numbering != none [
    #counter(math.equation).update(v => v - 1)
    #math.equation(it.body, block: true, numbering: none)
  ] else {
    it
  }
}
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering(el.numbering, ..counter(math.equation).at(el.location())))
  } else {
    it
  }
}
#show table.cell: set par(justify: false)
#set par(justify: true, leading: 0.62em, first-line-indent: 1.2em)
#set heading(numbering: "1.1.")
#show heading.where(level: 1): it => {
  v(1.1em, weak: true)
  set text(size: 12pt, weight: "bold")
  block(it)
  v(0.45em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.85em, weak: true)
  set text(size: 10.8pt, weight: "bold")
  block(it)
  v(0.35em, weak: true)
}
#show raw: set text(font: "Latin Modern Mono", size: 8.8pt)
#show figure.caption: set text(size: 9pt)

// Clean AMS-style theorem environments with single explicit canonical numbering
#let env-box(heading-label, title: none, italic: true, body) = {
  v(0.55em, weak: true)
  block(
    width: 100%,
    inset: (left: 0.8em, top: 0.45em, bottom: 0.45em, right: 0.4em),
    stroke: (left: 1.5pt + luma(140)),
    breakable: true,
    {
      set par(first-line-indent: 0pt)
      text(weight: "bold")[#heading-label]
      if title != none {
        text(weight: "bold")[ (#title)]
      }
      text(weight: "bold")[. ]
      if italic {
        emph(body)
      } else {
        body
      }
    }
  )
  v(0.55em, weak: true)
}

#let theorem(num, title: none, body) = env-box("Theorem " + num, title: title, italic: true, body)
#let proposition(num, title: none, body) = env-box("Proposition " + num, title: title, italic: true, body)
#let lemma(num, title: none, body) = env-box("Lemma " + num, title: title, italic: true, body)
#let corollary(num, title: none, body) = env-box("Corollary " + num, title: title, italic: true, body)
#let definition(num, title: none, body) = env-box("Definition " + num, title: title, italic: false, body)
#let remark(num, title: none, body) = env-box("Remark " + num, title: title, italic: false, body)

#let proof(body) = {
  v(0.25em, weak: true)
  block(breakable: true, {
    set par(first-line-indent: 0pt)
    emph[Proof. ]
    body
    h(1fr)
    $qed$
  })
  v(0.65em, weak: true)
}

// Convenience math macros
#let RR = $bb(R)$
#let CC = $bb(C)$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let NN = $bb(N)$
#let calM = $cal(M)$
#let calC = $cal(C)$
#let calE = $cal(E)$
#let calF = $cal(F)$
#let Re = $op("Re")$
#let Im = $op("Im")$

// Title Block
#let VERSION = "1.1.0"
#let RELEASE_DATE = "December 17, 2026"
#let ZENODO_DOI = "10.5281/zenodo.25330535"
#let CONCEPT_DOI = "10.5281/zenodo.25177524"
#let V1_0_2_DOI = "10.5281/zenodo.25178503"

#align(center)[
  #text(size: 15.5pt, weight: "bold")[
    The Spectral Cost of Adelic Divisibility:\
    Sharp Variational Trade-Offs Between Factorial-Ratio\
    Complexity and Zeros of the Riemann Zeta Function
  ]
  #v(0.65em)
  #text(size: 11pt)[Christopher Hamilton]
  #v(0.18em)
  #set par(justify: false)
  #text(size: 8.8pt, fill: luma(80))[
    Independent Researcher #sym.dot.c ORCID: #link("https://orcid.org/0009-0007-5367-8615")[`0009-0007-5367-8615`] #sym.dot.c `christopherhamiltonresearch@gmail.com`\
    Preprint v#VERSION (not yet peer reviewed) #sym.dot.c #RELEASE_DATE #sym.dot.c DOI: #link("https://doi.org/" + ZENODO_DOI)[#raw(ZENODO_DOI)]\
    Code: #link("https://github.com/hamiltoneyeinc/verified-research/tree/spectral-cost-adelic-divisibility-v" + VERSION + "/experiments/spectral-cost-adelic-divisibility")[`github.com/hamiltoneyeinc/verified-research`] (`experiments/spectral-cost-adelic-divisibility`)
  ]
]

#v(0.55em)

// Abstract
#pad(left: 0.35in, right: 0.35in)[
  #set text(size: 9.1pt)
  #set par(first-line-indent: 0pt)
  *Abstract.* Chebyshev's method bounds primes by encoding divisibility through nonnegative balanced linear combinations of floor functions $f_c (t) = sum_i c_i floor(a_i t)$ with denominator clearance $D in ZZ_(>0)$, which simultaneously realize integral factorial ratios $N_n = product_i floor(a_i n)!^(D c_i) in ZZ_(>0)$ via Legendre's formula and yield explicit prime-power bounds via Stirling's approximation. While Diamond and Erdős proved in 1980 that Chebyshev's elementary method yields arbitrarily sharp prime-number estimates via truncated Möbius inverses, the exact quantitative trade-off between approximation excess $epsilon(c)$ and certificate complexity, and its precise dependence on the zeros of $zeta(s)$, has remained implicit.

  We establish a sharp, unconditional spectral law governing one-sided Chebyshev/factorial majorization of the canonical tent spline $g(t) = 2(t-1)_+ - 3(t-2)_+ + (t-4)_+$. First, extending Bober's reflection identity for integral factorial-ratio step functions to rational weights and to the defect $f_c - g$, we show that $f_c (t) + f_c (L - t) = -sum_i c_i$ away from breakpoints collapses the nonlinear supremum height $norm(f_c)_infinity = norm(f_c - g)_infinity$ to the exact linear functional $K(c) = -sum_i c_i lt.eq B(c) = sum_i |c_i|$. Second, combining critical-strip Mellin continuation with a sharp bathtub rearrangement inequality yields the unconditional spectral lower bound $epsilon(c)^beta K(c)^(1-beta) gt.eq beta |calM g(rho)|$ for every nontrivial zero $rho = beta + i gamma$ of $zeta(s)$, giving the variational frontier $calE_B (X) gt.eq calE_K (X) gt.eq |calM g(rho)| (beta/(1-beta))^(1-beta) X^(beta-1)$ and an immediate bounded-height barrier forbidding $epsilon(c) arrow.r 0$ at fixed $K(c)$. Third, we construct two explicit rational majorant families from the Möbius convolution $G = mu * g$: a single-period signed-rounding family achieving $B lt.eq 2 V(T)$, $K = Q(T) lt.eq V(T)$, and $epsilon lt.eq (H_(T-1) V(T) + Q(T))/T$, and a two-scale binary carry-cover refinement eliminating the logarithmic factor with $B lt.eq 10 V(T)$, $K lt.eq 5 V(T)$, and $epsilon lt.eq (2 + 9/2 log 2) V(T)/T$. Together with the Littlewood--Titchmarsh characterization of the Mertens function, these upper and lower bounds prove the exact variational scaling law $lim_(X arrow.r infinity) (log calE_K (X))/(log X) = lim_(X arrow.r infinity) (log calE_B (X))/(log X) = Theta - 1$, where $Theta = sup {Re rho : zeta(rho) = 0}$.

  We formalize the analytic, combinatorial, and factorial-ratio core in Lean 4 (`v4.33.1`, 213 publicly audited theorems and lemmas, standalone `leanchecker` replay passing with standard Mathlib axioms only), verify the algebraic and categorical contract crossover (`Parent A` $arrow.r$ `Child B`) in FormalGen (`v4.12.0`, 245 kernel-audited declarations across three `StaticFamily` certificates, plus a 12-fault heterogeneous mutation benchmark with 12/12 detections), and execute a dual-oracle computational study (`FLINT/Arb + HiGHS` independently audited across six specified verification categories by a disjoint `PARI/GP + mpmath + Z3` implementation with zero recorded discrepancies). Experiments highlight three concrete phenomena: (i) Variant A's empirical normalized excess $(T epsilon_A)/V$ spans approximately $0.7978$--$1.5737$ across $T in [4, 512]$ (approximately $1.499$--$1.574$ for $T gt.eq 128$), well below Variant B's approximately $2.779$--$3.355$ despite Variant B's worst-case upper bound overtaking Variant A's at $T=20$; (ii) grid-restricted LP reconstruction on $L=120$ yields feasible rational certificates with $2 < K < 2 + 1.20 times 10^(-7)$ and $epsilon approx 0.081475$ ($14.1times$ below $2times$ Chebyshev) across four decades of $X$, illustrating the pre-asymptotic regime before the spectral wall forces $K arrow.r infinity$ along any sequence with $epsilon arrow.r 0$; and (iii) planted-zero controls confirm both the exact exponent shift $-1/2 arrow.r -1/4$ between planted complex zeros (on-line $b = 4$, off-line $b = 8$, matching the Theorem 1 lower curve within constant cost ratios $2.554$ and $1.766$) and complete infeasibility of balanced one-sided majorization under a real critical-strip zero.
]

#v(0.5em)

// =========================================================================
= Introduction
// =========================================================================

Recent developments at the interface of number theory, operator algebras, and formal mathematics have renewed attention on a classical organizing question: how do local divisibility constraints at individual primes assemble into global analytic control over the zeros of the Riemann zeta function $zeta(s)$? Deninger's dynamical program @deninger2023primes models primes as periodic orbits of a conjectural arithmetic flow whose trace formulas mirror Weil's explicit formula; Connes, Consani, and Moscovici @connes2025zeta construct truncated Euler-product spectral triples whose eigenvalues numerically approximate low-lying zeta zeros; and recent unrefereed December 2026 preprints on arithmetic tensor geometry @eto2026reading @openai2026atg @openai2026erh frame prime-counting bounds through local $p$-adic divisibility pressures balanced against global archimedean size (claiming a proof of the extended Riemann hypothesis). All theorems proved in the present work are logically independent of those unrefereed external claims (noting that if an external proof of ERH holds, then $Theta = 1/2$ and Theorem 3 immediately gives $calE_K (X) = X^(-1/2 + o(1))$ and $calE_B (X) = X^(-1/2 + o(1))$); here we isolate and settle a sharp, elementary, unconditionally verifiable core question at the common junction of Chebyshev's method, Nyman--Beurling approximation, and integral factorial ratios.

Consider a balanced rational floor combination
$ f_c (t) = sum_(i=1)^m c_i floor(a_i t), quad a_i in (0, 1] inter QQ, quad c_i in QQ, quad sum_(i=1)^m c_i a_i = 0. $ <eq:fc>
When $f_c (t) gt.eq 0$ for all $t > 0$ and $D in ZZ_(>0)$ clears the denominators of $c_i$, Legendre's formula implies that the factorial ratio
$ N_n (c) := product_(i=1)^m floor(a_i n)!^(D c_i) $ <eq:Nn>
is a positive integer for every $n gt.eq 1$, because its $p$-adic valuation satisfies $v_p (N_n (c)) = D sum_(j gt.eq 1) f_c (n / p^j) gt.eq 0$. If $f_c$ majorizes a fixed nonnegative test profile $g$ supported on $[1, 4]$, then every prime power $p^j lt.eq n$ contributes at least $D g(n/p^j) log p$ to $log N_n (c)$, while Stirling's formula bounds $(log N_n (c))/(D n)$ from above by $sum_i c_i a_i log a_i + O(B(c) (log n)/n)$, where $B(c) = sum_i |c_i|$ is the $ell^1$ certificate budget. The classic Chebyshev combination $floor(t) - floor(t/2) - floor(t/3) - floor(t/5) + floor(t/30)$ (doubled to majorize our spline $g$) illustrates this mechanism with $B = 10$, $K = 2$, and $epsilon approx 1.1494$.

Diamond and Erdős @diamond1980sharp (see also @diamond1982elementary) showed that Chebyshev's elementary method yields arbitrarily sharp prime-number estimates via truncated Möbius inverses. Meanwhile, Vasyunin @vasyunin1995biorthogonal, Burnol @burnol2002lower, and Báez-Duarte @baezduarte2003strengthening linked $L^2$ approximation by fractional-part dilations to the Nyman--Beurling criterion for the Riemann Hypothesis, while Bober @bober2009factorial (building on Vasyunin's conjectural list and hypergeometric classifications of Beukers--Heckman and Rodriguez-Villegas) classified height-1 integral factorial ratios completely and Soundararajan @soundararajan2022integral established structural restrictions and finiteness theorems for higher bounded-height integral factorial ratios. Yet two fundamental questions remained open in quantitative form:
1. *Exact spectral cost of one-sided majorization.* Given a target precision $epsilon(c) > 0$, how large must the certificate height $K(c) = norm(f_c)_infinity$ and $ell^1$ budget $B(c) = sum_i |c_i|$ be, and how sharply does this lower bound depend on the real parts $Re rho$ of the nontrivial zeros of $zeta(s)$?
2. *Sharp constructive matching and scaling exponent.* Can explicit, finite-support rational floor certificates match the spectral lower-bound exponent $X^(Theta - 1)$ across the variational frontiers $calE_K (X) = inf_c (epsilon(c) + K(c)/X)$ and $calE_B (X) = inf_c (epsilon(c) + B(c)/X)$, and what happens to the finite-horizon constants when logarithmic factors are removed by compositional carry repair?

== Main Contributions

We fix the canonical piecewise-linear tent spline
$ g(t) := 2(t-1)_+ - 3(t-2)_+ + (t-4)_+, quad (u)_+ := max(u, 0), $ <eq:g>
supported on $[1, 4]$, with $max_(t > 0) g(t) = g(2) = 2$, $integral_0^infinity g(t) t^(-2) d t = log 2$, and Mellin transform
$ calM g(s) := integral_0^infinity g(t) t^(-s-1) d t = ((2^(1-s) - 1)(2^(1-s) - 2))/(s(s-1)) quad (s in CC without {0, 1}), $ <eq:Mg>
which is explicitly nonvanishing throughout the entire open critical strip $0 < Re s < 1$. Let $calC(g)$ denote the admissible family of balanced rational floor certificates @eq:fc satisfying $f_c (t) gt.eq g(t)$ for all $t > 0$, with excess
$ epsilon(c) := integral_0^infinity (f_c (t) - g(t)) t^(-2) d t = sum_(i=1)^m c_i a_i log a_i - log 2 gt.eq 0, $ <eq:eps>
intrinsic height $K(c) := -sum_(i=1)^m c_i$, and $ell^1$ budget $B(c) := sum_(i=1)^m |c_i|$. Define the variational frontiers
$ calE_K (X) := inf_(c in calC(g)) (epsilon(c) + (K(c))/X), quad calE_B (X) := inf_(c in calC(g)) (epsilon(c) + (B(c))/X) quad (X > 0). $ <eq:frontiers>

Our main theoretical, formal, and experimental results are:

- *Exact linear height identity (Proposition 2.3).* Extending Bober's reflection identity for integral factorial-ratio step functions @bober2009factorial (Lemma 3.4) to rational weights and to the defect $f_c - g$, every $c in calC(g)$ with clearing period $L$ satisfies $f_c (t) + f_c (L - t) = -sum_i c_i$ away from breakpoints, whence $sup_(t > 0) f_c (t) = sup_(t > 0) (f_c (t) - g(t)) = K(c) = -sum_i c_i lt.eq B(c)$. This turns the supremum-norm variational problem $calE_K (X)$ into an exact linear program on every finite rational grid.
- *Unconditional spectral lower bound & bounded-height barrier (Theorem 1 & Corollary 1.1).* For every $c in calC(g)$ and every nontrivial zero $rho = beta + i gamma$ of $zeta(s)$ ($0 < beta < 1$),
  $ epsilon(c)^beta K(c)^(1-beta) gt.eq beta |calM g(rho)|, quad calE_B (X) gt.eq calE_K (X) gt.eq |calM g(rho)| (beta/(1-beta))^(1-beta) X^(beta-1). $
  At $rho_1 approx 1/2 + 14.134725 i$, $|calM g(rho_1)| approx 0.03983234$, forcing $epsilon(c) K(c) gt.eq 3.9665 times 10^(-4)$ unconditionally. In particular, *bounded-height certificates ($K(c) = 2$) can never drive $epsilon(c) arrow.r 0$*: they hit a hard spectral floor $epsilon(c) gt.eq (|calM g(rho_1)|^2) / 8 gt.eq 1.9832 times 10^(-4)$.
- *Two explicit constructive certificate families (Theorems 2A and 2B).* From the Möbius convolution $G(u) = sum_(n lt.eq u) mu(n) g(u/n)$ with positive, negative, and total variations $P(T), Q(T), V(T) = P(T) + Q(T)$ on $[1, T]$, we construct:
  1. *Variant A (single-period signed rounding on $1/T ZZ$, $T gt.eq 4$):* global $T$-periodic majorization with $B(c_T) lt.eq 2 V(T)$, exact height $K(c_T) = Q(T) lt.eq V(T)$, and $epsilon(c_T) lt.eq (H_(T-1) V(T) + Q(T))/T$.
  2. *Variant B (two-scale binary carry-cover refinement on $1/(2T^2) ZZ$, $T gt.eq 4$):* removes the harmonic factor $H_(T-1)$ completely, achieving $B lt.eq 10 V(T)$, $K lt.eq 5 V(T)$, and $T epsilon / V(T) lt.eq 1 + H_(2T^2-1)/(2T) + 4(1 + 1/(2T)) log 2 lt.eq 2 + 9/2 log 2 approx 5.119$.
- *Exact variational scaling law for $Theta = sup Re rho$ (Theorem 3).* Combining Theorem 1 with Variant A/B and the classical Littlewood--Titchmarsh characterization of $M(x) = sum_(n lt.eq x) mu(n)$, we prove
  $ lim_(X arrow.r infinity) (log calE_K (X))/(log X) = lim_(X arrow.r infinity) (log calE_B (X))/(log X) = Theta - 1. $
  Defining the inverse variational scales $X_(min,K)(m) := inf {X > 0 : calE_K (X) lt.eq 1/m}$, $X_(min,B)(m) := inf {X > 0 : calE_B (X) lt.eq 1/m}$ and raw-complexity infima $kappa_K (m) := inf {K(c) : epsilon(c) lt.eq 1/m}$, $kappa_B (m) := inf {B(c) : epsilon(c) lt.eq 1/m}$, the Riemann Hypothesis ($Theta = 1/2$) is equivalent to each of $X_(min,K)(m) = m^(2 + o(1))$, $X_(min,B)(m) = m^(2 + o(1))$, $kappa_K (m) = m^(1 + o(1))$, and $kappa_B (m) = m^(1 + o(1))$.
- *Direct factorial-ratio and prime-power realization (Corollary 4 & Remark 5).* Every $c in calC(g)$ produces positive integers $N_n (c)$ satisfying exact prime-power inequalities linking Chebyshev's prime sums to Stirling's entropy $log 2 + epsilon(c)$ with explicit constant $C_"Stirl" = 3$, together with a clean, elementary Jensen comparison to unit-distance Smith pressure in arithmetic tensor geometry.
- *Planted-zero sharpness & real-zero impossibility (Theorem 5 & Proposition 6).* Replacing floor dilates by the compact generator $K_b (t) = g(t) + b g(t/16)$ ($b in {4, 8}$) plants an explicit Mellin zero at $Re rho_b = (log b)/(log 16) in {1/2, 3/4}$ and exhibits exact telescoping majorants matching Theorem 1's exponent ($-1/2 arrow.r -1/4$) within constant product ratios $2.554$ ($b=4$) and $1.550$ ($b=8$) and constant plotted cost ratios $2.554$ ($b=4$) and $1.766$ ($b=8$). Conversely (Proposition 6), any real-valued measurable kernel with an absolutely convergent Mellin zero at a *real* point $sigma_0 in (0, 1)$ (and in particular any *balanced* combination of dilates of $N_8 (t) = floor(t) - 8 floor(t/16)$, where $sigma_0 = 3/4$) admits *no* bounded majorant $f gt.eq g$ vanishing on $(0, 1)$.
- *Machine-checked proofs, FormalGen crossover, and dual-oracle verification.* We verify the analytic and combinatorial core in Lean 4 (`v4.33.1`), verify the algebraic and categorical contract crossover (`Parent A` $arrow.r$ `Child B`) in FormalGen (`v4.12.0`, 245 declarations across three `StaticFamily` certificates plus a 12-fault heterogeneous mutation benchmark), and cross-verify six specified computational audit categories across two disjoint software stacks (`FLINT/Arb + HiGHS` vs. an independent `PARI/GP + mpmath + Z3` implementation) with zero recorded discrepancies.

== Organization

Section 2 develops the canonical spline $g$, the exact height identity (Proposition 2.3), and the unconditional spectral lower bound (Theorem 1). Section 3 constructs Variants A and B (Theorems 2A and 2B) via a unified two-scale rounding analysis and derives the variational scaling equivalence with $Theta$ (Theorem 3). Section 4 proves the factorial-ratio and prime-power realization (Corollary 4) and records the exact Jensen comparison to unit-distance Smith pressure (Remark 5). Section 5 presents the planted-zero control (Theorem 5) and real-zero impossibility (Proposition 6). Section 6 details the Lean 4 (`v4.33.1`) and FormalGen (`v4.12.0`) formalizations with explicit scope boundaries, and Section 7 reports the dual-oracle computational experiments and empirical findings.

// =========================================================================
= Spline and Spectral Bound
// =========================================================================

== Target Spline

Let $g(t) = 2(t-1)_+ - 3(t-2)_+ + (t-4)_+$. Explicitly,
$ g(t) = cases(
  0 & "if" t lt.eq 1 "or" t gt.eq 4,
  2(t-1) & "if" 1 lt.eq t lt.eq 2,
  4 - t & "if" 2 lt.eq t lt.eq 4.
) $
Thus $g$ is continuous, piecewise affine with breakpoints only at $t in {1, 2, 4}$, satisfies $0 lt.eq g(t) lt.eq 2 = g(2)$, and vanishes identically outside $(1, 4)$.

#lemma("2.1", title: "Mellin transform and critical-strip nonvanishing")[
  The target spline satisfies $integral_0^infinity g(t) t^(-2) d t = log 2$. For every $s in CC without {0, 1}$, the Mellin transform @eq:Mg evaluates to
  $ calM g(s) = ((2^(1-s) - 1)(2^(1-s) - 2))/(s(s-1)). $
  Moreover, $calM g(s) != 0$ for every $s in CC$ with $0 < Re s < 1$.
]

#proof[
  Splitting the compactly supported integral over $[1, 2]$ and $[2, 4]$ yields
  $ integral_1^2 (2t - 2) t^(-2) d t + integral_2^4 (4 - t) t^(-2) d t = (2 log 2 - 1) + (1 - log 2) = log 2. $
  Similarly, for $s in CC without {0, 1}$, integrating $t^(-s)$ and $t^(-s-1)$ termwise on $[1, 2]$ and $[2, 4]$ gives
  $ calM g(s) = 2 (2^(1-s) - 1)/(1-s) - 2 (2^(-s) - 1)/(-s) - (4^(1-s) - 2^(1-s))/(1-s) + 4 (4^(-s) - 2^(-s))/(-s). $
  Writing $4^(1-s) = (2^(1-s))^2$ and $4^(-s) = 4^(-1) (2^(1-s))^2$, putting both terms over the common denominator $s(s-1)$ simplifies the numerator identically to $(2^(1-s) - 1)(2^(1-s) - 2)$. Finally, if $0 < Re s < 1$, then $1 < 2^(1 - Re s) = |2^(1-s)| < 2$, so neither $2^(1-s) - 1$ nor $2^(1-s) - 2$ can vanish.
]

== Linear Height Identity

Extending the classical reflection symmetry of balanced factorial-ratio step functions (going back to Chebyshev and Landau, and recorded cleanly in Bober @bober2009factorial, Lemma 3.4) to rational weights and to the defect $h_c = f_c - g$, we establish the exact linear height law on our admissible certificate family.

#definition("2.2", title: "Balanced floor certificate family")[
  A certificate $c$ is a finitely supported function $c : (0, 1] inter QQ arrow.r QQ$, written canonically as $c = {(a_i, c_i)}_(i=1)^m$ with *distinct* frequencies $a_i in (0, 1] inter QQ$ and nonzero weights $c_i = c(a_i) in QQ$. It belongs to $calC(g)$ if:
  1. *(Balance)* $sum_(i=1)^m c_i a_i = 0$;
  2. *(Majorization)* $f_c (t) := sum_(i=1)^m c_i floor(a_i t) gt.eq g(t)$ for all $t > 0$.
  Its *clearing period* is any integer $L gt.eq 4$ such that $a_i L in ZZ$ for all $i$; its *$ell^1$ budget* is $B(c) := sum_(i=1)^m |c_i|$ (unambiguously defined on the canonical distinct-frequency representation); its *linear height* is $K(c) := -sum_(i=1)^m c_i$; and its *excess* is $epsilon(c) := integral_0^infinity (f_c (t) - g(t)) t^(-2) d t$.
]

#proposition("2.3", title: "Exact antisymmetry, periodicity reduction, and linear height")[
  Let $c = {(a_i, c_i)}_(i=1)^m$ be balanced ($sum_i c_i a_i = 0$) with clearing period $L gt.eq 4$. Then:
  1. $f_c (t) = -sum_(i=1)^m c_i {a_i t}$ for all $t in RR$, so $f_c$ is $L$-periodic and vanishes identically on $(0, 1)$.
  2. *(Periodicity reduction)* $f_c (t) gt.eq g(t)$ for all $t > 0$ if and only if $f_c (t) gt.eq g(t)$ for all $t in (0, L)$.
  3. *(Exact antisymmetry)* For every $t in RR$ such that $a_i t in.not ZZ$ for all $i$,
     $ f_c (t) + f_c (L - t) = -sum_(i=1)^m c_i = K(c). $
     In particular, $f_c (t) = K(c)$ identically on $(L - 1, L)$.
  4. *(Exact linear height)* If $c in calC(g)$, then $0 lt.eq f_c (t) lt.eq K(c)$ for all $t in RR$, $0 lt.eq h_c (t) := f_c (t) - g(t) lt.eq K(c)$ for all $t > 0$, and
     $ sup_(t > 0) f_c (t) = sup_(t > 0) h_c (t) = K(c) = -sum_(i=1)^m c_i lt.eq B(c). $
]

#proof[
  (1) Using $floor(x) = x - {x}$ and $sum_i c_i a_i = 0$, we obtain $f_c (t) = -sum_i c_i {a_i t}$. Since $a_i L in ZZ$, ${a_i (t + L)} = {a_i t}$, establishing $L$-periodicity. For $t in (0, 1)$ and $0 < a_i lt.eq 1$, we have $0 < a_i t < 1$, hence $floor(a_i t) = 0$ and $f_c (t) = 0$.

  (2) If $t gt.eq L gt.eq 4$, then $g(t) = 0$. Writing $t = q L + r$ with $q in ZZ_(gt.eq 1)$ and $r in [0, L)$, periodicity gives $f_c (t) = f_c (r)$. Either $r = 0$ (where $f_c (0) = 0 = g(t)$) or $r in (0, L)$ (where $f_c (r) gt.eq g(r) gt.eq 0 = g(t)$).

  (3) If $a_i t in.not ZZ$, then ${a_i (L - t)} = {-a_i t} = 1 - {a_i t}$, so
  $ f_c (t) + f_c (L - t) = -sum_(i=1)^m c_i ({a_i t} + 1 - {a_i t}) = -sum_(i=1)^m c_i = K(c). $
  For $t in (L - 1, L)$, $L - t in (0, 1)$, so $a_i (L - t) in (0, 1)$ is never an integer and $f_c (L - t) = 0$, giving $f_c (t) = K(c)$.

  (4) For any $t in RR$, choosing $n in NN$ so that $t + n L > 0$ gives $f_c (t) = f_c (t + n L) gt.eq g(t + n L) gt.eq 0$. Since $f_c$ is right-continuous and locally constant on the right at every $t$, there exists $u > t$ with $f_c (u) = f_c (t)$ and $a_i u in.not ZZ$ for all $i$. By (3) and nonnegativity, $f_c (t) = f_c (u) = K(c) - f_c (L - u) lt.eq K(c)$. Thus $0 lt.eq h_c (t) = f_c (t) - g(t) lt.eq f_c (t) lt.eq K(c)$ for all $t > 0$. Equality of both suprema with $K(c)$ is attained at $t = 2L - 1/2 > 4$, where $g(t) = 0$ and $f_c (2L - 1/2) = f_c (L - 1/2) = K(c)$. Finally, $K(c) = sum_i (-c_i) lt.eq sum_i |c_i| = B(c)$.
]

== Spectral Lower Bound

#lemma("2.4", title: "Critical-strip Mellin identity and closed-form excess")[
  For every balanced family $c = {(a_i, c_i)}_(i=1)^m$:
  1. For all $s in CC$ with $0 < Re s < 1$,
     $ calM f_c (s) := integral_0^infinity f_c (t) t^(-s-1) d t = (zeta(s))/s sum_(i=1)^m c_i a_i^s. $ <eq:Mfc>
  2. At $s = 1$, the removable singularity of $zeta(s) sum_i c_i a_i^s$ yields $calM f_c (1) = integral_0^infinity f_c (t) t^(-2) d t = sum_(i=1)^m c_i a_i log a_i$, and consequently the exact excess formula @eq:eps:
     $ epsilon(c) = integral_0^infinity (f_c (t) - g(t)) t^(-2) d t = sum_(i=1)^m c_i a_i log a_i - log 2. $
]

#proof[
  For $Re s > 1$, dominated convergence applied to $floor(t) = sum_(n=1)^infinity bold(1)_(t gt.eq n)$ yields $integral_0^infinity floor(t) t^(-s-1) d t = zeta(s)/s$, and scaling $t mapsto a_i t$ gives $calM f_c (s) = (zeta(s)/s) P_c (s)$, where $P_c (s) := sum_i c_i a_i^s$. Because $f_c$ is bounded ($|f_c (t)| lt.eq B(c)$) and vanishes on $(0, 1)$, $s calM f_c (s)$ is analytic on the entire right half-plane $Re s > 0$. Meanwhile, balance implies $P_c (1) = 0$ with $P_c^prime (1) = sum_i c_i a_i log a_i$. Since $zeta(s)$ has a simple pole of residue $1$ at $s = 1$, the product $zeta(s) P_c (s)$ extends analytically across $s = 1$ with value $P_c^prime (1)$. By the identity theorem on the connected half-plane $Re s > 0$, $s calM f_c (s) = zeta(s) P_c (s)$ for all $Re s > 0$ (interpreted as $P_c^prime (1)$ at $s = 1$). Dividing by $s$ gives @eq:Mfc on $0 < Re s < 1$, and evaluating at $s = 1$ gives $calM f_c (1) = sum_i c_i a_i log a_i$, whence subtracting $calM g(1) = log 2$ yields @eq:eps.
]

#lemma("2.5", title: "Sharp bathtub rearrangement inequality")[
  Let $0 < beta < 1$, $K gt.eq 0$, and let $H : (0, 1] arrow.r [0, K]$ be measurable with $epsilon = integral_0^1 H(u) d u$. Then
  $ integral_0^1 H(u) u^(beta - 1) d u lt.eq (K^(1-beta) epsilon^beta)/beta. $ <eq:bathtub>
]

#block(breakable: false)[
#proof[
  If $K = 0$ or $epsilon = 0$, then $H = 0$ almost everywhere and both sides vanish. Otherwise $0 < tau := epsilon / K lt.eq 1$. Let $J(u) := K bold(1)_((0, tau])(u)$, so $integral_0^1 J(u) d u = epsilon$. Since $u mapsto u^(beta-1)$ is strictly decreasing on $(0, 1]$, we have $(H(u) - J(u))(u^(beta-1) - tau^(beta-1)) lt.eq 0$ pointwise on $(0, 1]$: for $u lt.eq tau$, $H(u) lt.eq K = J(u)$ and $u^(beta-1) gt.eq tau^(beta-1)$; for $u > tau$, $H(u) gt.eq 0 = J(u)$ and $u^(beta-1) lt.eq tau^(beta-1)$. Integrating over $(0, 1]$ and using $integral_0^1 (H - J) d u = 0$ yields
  $ integral_0^1 H(u) u^(beta-1) d u lt.eq integral_0^1 J(u) u^(beta-1) d u = K (tau^beta)/beta = (K^(1-beta) epsilon^beta)/beta. $
]
]

#theorem("1", title: "Unconditional spectral lower bound")[
  For every $c in calC(g)$ and every nontrivial zero $rho = beta + i gamma$ of $zeta(s)$ ($0 < beta < 1$):
  1. *(Precision--height trade-off)*
     $ epsilon(c)^beta K(c)^(1-beta) gt.eq beta |calM g(rho)| > 0. $ <eq:thm1-prod>
  2. *(Variational frontier lower bound)* For every $X > 0$,
     $ calE_B (X) gt.eq calE_K (X) gt.eq |calM g(rho)| (beta/(1-beta))^(1-beta) X^(beta-1). $ <eq:thm1-var>
  3. *(Critical-line specialization)* At any zero with $beta = 1/2$,
     $ epsilon(c) K(c) gt.eq 1/4 |calM g(rho)|^2, quad calE_B (X) gt.eq calE_K (X) gt.eq |calM g(rho)| X^(-1/2). $ <eq:thm1-half>
]

#proof[
  Since $zeta(rho) = 0$, @eq:Mfc implies $calM f_c (rho) = 0$, hence $calM h_c (rho) = calM f_c (rho) - calM g(rho) = -calM g(rho)$ for $h_c = f_c - g$. Substituting $u = 1/t$ and noting that $h_c$ vanishes on $(0, 1)$ gives
  $ |calM g(rho)| = |integral_0^1 h_c (u^(-1)) u^(rho - 1) d u| lt.eq integral_0^1 h_c (u^(-1)) u^(beta - 1) d u. $
  By Proposition 2.3, $H(u) := h_c (u^(-1))$ satisfies $0 lt.eq H(u) lt.eq K(c)$ on $(0, 1]$ and $integral_0^1 H(u) d u = integral_1^infinity h_c (t) t^(-2) d t = epsilon(c)$. Applying Lemma 2.5 immediately yields @eq:thm1-prod, with strict positivity by Lemma 2.1.

  For @eq:thm1-var, weighted AM--GM with weights $beta$ and $1 - beta$ applied to $epsilon(c)$ and $(beta/(1-beta)) K(c) / X$ gives
  $ beta (epsilon(c) + (K(c))/X) = beta epsilon(c) + (1-beta) (beta/(1-beta) (K(c))/X) gt.eq epsilon(c)^beta K(c)^(1-beta) (beta/(1-beta))^(1-beta) X^(beta-1). $
  Substituting @eq:thm1-prod and dividing by $beta$ gives the lower bound on $calE_K (X)$, and $K(c) lt.eq B(c)$ yields $calE_B (X) gt.eq calE_K (X)$. Setting $beta = 1/2$ gives @eq:thm1-half.
]

Theorem 1 provides an $L^infinity$/$L^1$ one-sided counterpart to Burnol's $L^2$ spectral lower bound @burnol2002lower in the Nyman--Beurling framework, replacing Hilbert-space projection by the sharp bathtub rearrangement of Lemma 2.5.

#corollary("1.1", title: "Bounded-height barrier")[
  Let $K_0 gt.eq 2$. Every certificate $c in calC(g)$ of bounded height $K(c) lt.eq K_0$ obeys
  $ epsilon(c) gt.eq sup_(zeta(rho)=0, thin 0 < Re rho < 1) ((beta |calM g(rho)|)/(K_0^(1-beta)))^(1/beta) gt.eq (|calM g(rho_1)|^2)/(4 K_0). $
  In particular, minimal-height certificates achieving the pointwise floor $K(c) = 2 = max g$ satisfy $epsilon(c) gt.eq (|calM g(rho_1)|^2) / 8 gt.eq 1.9832 times 10^(-4)$ unconditionally; driving $epsilon(c) arrow.r 0$ requires $K(c) = Omega(epsilon(c)^(-1))$ (and $Omega(epsilon(c)^(-beta/(1-beta)))$ if any zero has $Re rho = beta > 1/2$).
]

// =========================================================================
= Constructive Bounds
// =========================================================================

To match Theorem 1 from above, we adapt the truncated Möbius-convolution device of Diamond and Erdős @diamond1980sharp quantitatively to our canonical spline $g$, defining for $u > 0$:
$ G(u) := sum_(1 lt.eq n lt.eq u) mu(n) g(u/n). $ <eq:G>
By Möbius inversion, $g(t) = sum_(1 lt.eq m lt.eq t) G(t/m)$ for all $t > 0$. Because $g(u/n)$ is piecewise affine with breakpoints solely at $u in {n, 2n, 4n} subset ZZ$, $G$ is continuous, vanishes for $u lt.eq 1$, and is affine on every unit interval $[k, k+1]$ ($k in ZZ_(gt.eq 1)$) with constant rational slope
$ s_k := G(k+1) - G(k) = 2 sum_(floor(k/2) < n lt.eq k) (mu(n))/n - sum_(floor(k/4) < n lt.eq floor(k/2)) (mu(n))/n. $ <eq:sk>
For any integer truncation horizon $T gt.eq 4$, define the exact positive, negative, and total variation masses of $G$ on $[1, T]$:
$ P(T) := sum_(k=1)^(T-1) (s_k)_+, quad Q(T) := sum_(k=1)^(T-1) (-s_k)_+, quad V(T) := P(T) + Q(T) = sum_(k=1)^(T-1) |s_k|. $ <eq:PQV>

== Variant A

Our first construction works directly on the single-period grid ${1/T, 2/T, dots, T/T}$ and closes the linear balance defect with a single atom at $a = 1/T$.

#theorem("2A", title: "Single-period harmonic majorant family (Variant A)")[
  Let $T gt.eq 4$ be an integer. For $u in [1, T]$, define the rounded step kernels
  $ a_+(u) := (ceil(T/u))/T, quad a_-(u) := (floor(T/u))/T, $
  and define the rational floor combination on ${1/T, 2/T, dots, T/T}$ by
  $ f_T^((A))(t) := integral_1^T floor(a_+(u) t) d G_+(u) - integral_1^T floor(a_-(u) t) d G_-(u) - P(T) floor(t/T), $ <eq:varA>
  where $d G_+(u) = (s_(floor(u)))_+ d u$ and $d G_-(u) = (-s_(floor(u)))_+ d u$. Writing @eq:varA in canonical form $f_T^((A))(t) = sum_(m=1)^T c_m^((A)) floor((m/T) t)$, we have:
  1. *(Admissibility & exact height)* $c^((A)) in calC(g)$ with clearing period $L = T$, $ell^1$ budget $B(c^((A))) lt.eq 2 V(T)$, and exact height $K(c^((A))) = Q(T) lt.eq V(T)$.
  2. *(Harmonic excess bound)* Letting $H_(T-1) := sum_(j=1)^(T-1) 1/j$,
     $ epsilon(c^((A))) lt.eq (H_(T-1) V(T) + Q(T))/T. $ <eq:varA-eps>
  3. *(Free variation lower bound)* Combining @eq:varA-eps with Theorem 1 at any zero $rho = beta + i gamma$ yields $V(T) gt.eq beta |calM g(rho)| (T / (H_(T-1) + 1))^beta$ (in particular $V(T) gt.eq (1/2) |calM g(rho)| sqrt(T / (H_(T-1) + 1))$ on the critical line).
]

#proof[
  Because $s_k$ is constant on $(k, k+1)$ and $ceil(T/u), floor(T/u)$ jump only at $u = T/m$ ($m = 1, dots, T$), both integrals in @eq:varA collapse to exact finite rational sums supported on ${1/T, dots, T/T}$.

  *Exact Möbius floor identity and balance.* Since $G(v) = integral_1^v d G(u)$ vanishes for $v lt.eq 1$, Möbius inversion $g(t) = sum_(1 lt.eq m lt.eq t) G(t/m)$ gives
  $ g(t) = sum_(m=1)^floor(t) integral_1^(t/m) d G(u) = integral_1^t floor(t/u) d G(u) = integral_1^T floor(t/u) d G(u) quad (0 < t lt.eq T). $ <eq:g-floor-G>
  Setting $t = T gt.eq 4$ gives $integral_1^T floor(T/u) d G(u) = g(T) = 0$. Moreover, $ceil(T/u) = floor(T/u) + 1$ for almost every $u in (1, T)$ (away from the finite set ${T/m}$). The unadjusted slope sum therefore satisfies
  $ T (integral_1^T a_+(u) d G_+(u) - integral_1^T a_-(u) d G_-(u)) &= integral_1^T (floor(T/u) + 1) d G_+(u) - integral_1^T floor(T/u) d G_-(u) \
    &= integral_1^T floor(T/u) d G(u) + integral_1^T d G_+(u) = P(T). $
  Subtracting the single atom $P(T) floor(t/T)$ cancels this slope sum identically: $sum_(m=1)^T c_m^((A)) (m/T) = P(T)/T - P(T)/T = 0$.

  *Global majorization, exact height, and $ell^1$ budget.* For $t in (0, T)$, $floor(t/T) = 0$, while $a_+(u) gt.eq 1/u$ and $a_-(u) lt.eq 1/u$ give
  $ f_T^((A))(t) = integral_1^T floor(a_+(u) t) d G_+(u) - integral_1^T floor(a_-(u) t) d G_-(u) gt.eq integral_1^T floor(t/u) d G(u) = g(t). $
  By Proposition 2.3(2) with clearing period $L = T gt.eq 4$, $f_T^((A))(t) gt.eq g(t)$ for all $t > 0$, so $c^((A)) in calC(g)$. Summing all weights gives $sum_(m=1)^T c_m^((A)) = P(T) - Q(T) - P(T) = -Q(T)$, so Proposition 2.3(4) yields $K(c^((A))) = Q(T) lt.eq V(T)$. By the triangle inequality, $B(c^((A))) lt.eq P(T) + Q(T) + P(T) = V(T) + P(T) lt.eq 2 V(T)$.

  *Harmonic excess bound.* Split $epsilon(c^((A))) = integral_0^T (f_T^((A)) - g) t^(-2) d t + integral_T^infinity f_T^((A))(t) t^(-2) d t$. Since $f_T^((A))(t) lt.eq K(c^((A))) = Q(T)$ everywhere, the tail obeys $integral_T^infinity f_T^((A))(t) t^(-2) d t lt.eq Q(T)/T$. On $(0, T)$, grouping by the integer bucket $k = floor(T/u) in {1, dots, T - 1}$ shows that both nonnegative rounding gaps $floor(((k+1)/T) t) - floor(t/u)$ and $floor(t/u) - floor((k/T) t)$ are bounded pointwise by the threshold step $floor(((k+1)/T) t) - floor((k/T) t)$, whose exact weighted integral over $(0, T]$ equals
  $ integral_0^T (floor(((k+1)/T) t) - floor((k/T) t)) t^(-2) d t = (H_k)/T lt.eq (H_(T-1))/T. $
  Integrating against $d G_+ + d G_- = |d G|$ yields $integral_0^T (f_T^((A)) - g) t^(-2) d t lt.eq H_(T-1) V(T)/T$; adding the tail bound $Q(T)/T$ gives @eq:varA-eps. Finally, substituting @eq:varA-eps and $K(c^((A))) lt.eq V(T)$ into @eq:thm1-prod gives $beta |calM g(rho)| lt.eq (V(T) (H_(T-1) + 1)/T)^beta V(T)^(1-beta) = V(T) ((H_(T-1) + 1)/T)^beta$, proving (3).
]

== Variant B

The single-period bound @eq:varA-eps carries a logarithmic factor $H_(T-1) approx log T$. By lifting the rounding grid to a two-scale period $L = q T$ with even multiplier $q = 2T$ ($L = 2T^2$) and grafting a balanced binary carry-cover repair sum $R(t)$ to restore nonnegativity on $[T, L)$, we remove $H_(T-1)$ completely.

#lemma("3.1", title: "Binary carry-cover positivity")[
  Let $T gt.eq 4$ and $q gt.eq 2$ be integers, and let $L = q T$. For $j = 1, dots, q$, define the balanced binary carry pulse
  $ b_j (t) := floor((2 j t)/L) - 2 floor((j t)/L) in {0, 1}, $
  and set $R(t) := (4 V)/q sum_(j=1)^q b_j (t)$ for $V > 0$. Then:
  1. $R(t) gt.eq 0$ for all $t in RR$, $R$ is balanced with clearing period $L$, and $K(R) = 4 V$. When $q$ is even, merging overlapping frequencies $2j = j'$ yields exact $ell^1$ budget $B(R) = 8 V$ (while odd $q$ gives $8V + 4V/q$).
  2. For every $t in [T, L)$, at least $q/4$ indices $j in {1, dots, q}$ satisfy $b_j (t) = 1$; hence $R(t) gt.eq V$ for all $t in [T, L)$.
  3. The excess integral of $R$ obeys
     $ integral_0^infinity R(t) t^(-2) d t = (4 V log 2)/q sum_(j=1)^q (2j)/L = (4 V log 2)/T (1 + 1/q). $ <eq:R-eps>
]

#proof[
  (1) Since $floor(2y) - 2 floor(y) = bold(1)_({y} gt.eq 1/2) in {0, 1}$, $R(t) gt.eq 0$. Balance holds termwise: $(2j/L) - 2(j/L) = 0$. The negative coefficient sum is $-(4V/q) sum_(j=1)^q (1 - 2) = 4V$. When $q$ is even, merging overlapping indices $2j = j'$ across $1 lt.eq m lt.eq 2q$ gives coefficients $-w$ on even $m lt.eq q$, $-2w$ on odd $m lt.eq q$, and $+w$ on even $m in (q, 2q]$ (with $w = 4V/q$), whose $ell^1$ sum is $(q/2) w + (q/2)(2w) + (q/2) w = 2 q w = 8 V$.

  (2) Let $x := t/L in [1/q, 1)$ and $S_q (x) := sum_(j=1)^q bold(1)_({j x} gt.eq 1/2)$. We first claim a *window block lemma*: for any $u > 0$, integer $d gt.eq 1$ with $d u lt.eq 1/2 lt.eq (d+1) u$, and $y in [0, 1)$,
  $ sum_(i=0)^(2d) bold(1)_({y + i u} gt.eq 1/2) gt.eq d. $ <eq:block-lemma>
  Indeed, if $y < 1/2$, set $r := ceil((1/2 - y)/u) lt.eq d + 1$; then for every $0 lt.eq i < d$, $1/2 lt.eq y + (r+i) u < 1/2 + u + (d-1) u = 1/2 + d u lt.eq 1$, yielding $d$ consecutive hits inside ${0, dots, 2d}$. If $y gt.eq 1/2$, pair each $i in {0, dots, d-1}$ with $d + 1 + i lt.eq 2d$: either $y + i u < 1$ (so ${y + i u} in [1/2, 1)$ hits), or $y + i u gt.eq 1$, in which case $1/2 lt.eq (d+1) u lt.eq y + (d+1+i) u - 1 < 1 + 2 d u - 1 lt.eq 1$ (so ${y + (d+1+i) u} in [1/2, 1)$ hits). Each of the $d$ disjoint pairs contributes at least one hit, proving @eq:block-lemma.

  Next, by strong induction on $q gt.eq 2d$, if the initial prefix ${1, dots, 2d}$ contains at least $d$ hits and every window of length $2d+1$ contains at least $d$ hits, then $4 S_q (x) gt.eq q$: for $2d lt.eq q lt.eq 4d$ the prefix alone gives $4 S_q (x) gt.eq 4d gt.eq q$, and for $q > 4d$ splitting off the trailing window of length $2d+1$ adds at least $d$ hits while $4d gt.eq 2d + 1$.

  Now split $x in [1/q, 1)$ into two cases:
  - *Case $x < 1/2$:* Set $d := ceil(1/(2x)) - 1 gt.eq 1$, so $d x < 1/2 lt.eq (d+1) x$ and $2d lt.eq q$ (as $x gt.eq 1/q$). For $j = d+1, dots, 2d$, $1/2 lt.eq j x < 1$, providing $d$ hits in ${1, dots, 2d}$; applying @eq:block-lemma with $u = x$ and the induction gives $4 S_q (x) gt.eq q$.
  - *Case $x gt.eq 1/2$:* Set $z := 1 - x in (0, 1/2]$ and $d := floor(1/(2z)) gt.eq 1$, so $d z lt.eq 1/2 < (d+1) z$. For every $j = 1, dots, d$, ${j x} = 1 - j z in [1/2, 1)$. If $q < 2d$, the first $min(d, q)$ indices already give $min(d, q) gt.eq q/2 gt.eq q/4$ hits; if $q gt.eq 2d$, reversing each $(2d+1)$-window transforms step $+x$ into step $+z$ modulo $1$, so @eq:block-lemma with $u = z$ and the induction again yield $4 S_q (x) gt.eq q$.
  Hence $R(t) = (4V/q) S_q (t/L) gt.eq V$ for all $t in [T, L)$.

  (3) Applying Lemma 2.4(2) to each balanced pulse $b_j (t) = floor((2j/L) t) - 2 floor((j/L) t)$ gives $integral_0^infinity b_j (t) t^(-2) d t = (2j/L) log(2j/L) - 2(j/L) log(j/L) = (2 j log 2)/L$. Summing over $j = 1, dots, q$ using $sum_(j=1)^q j = q(q+1)/2$ and $L = q T$ yields @eq:R-eps.
]

#theorem("2B", title: "Two-scale log-free carry-cover refinement (Variant B)")[
  Let $T gt.eq 4$ be an integer, $q := 2T$, and $L := q T = 2T^2$. Define $a_+^((B))(u) := ceil(L/u)/L$, $a_-^((B))(u) := floor(L/u)/L$, and
  $ F_T (t) := integral_1^T floor(a_+^((B))(u) t) d G_+(u) - integral_1^T floor(a_-^((B))(u) t) d G_-(u) - Delta_T floor(t/T), $
  where $Delta_T := (1/q) (integral_1^T ceil(L/u) d G_+(u) - integral_1^T floor(L/u) d G_-(u))$ balances $F_T$ exactly on the grid $1/L ZZ$. Set
  $ f_T^((B))(t) := F_T (t) + R(t), quad R(t) := (4 V(T))/q sum_(j=1)^q (floor((2 j t)/L) - 2 floor((j t)/L)). $ <eq:varB>
  Then $c^((B)) in calC(g)$ with clearing period $L = 2T^2$, and:
  1. *(Linear complexity)* $K(c^((B))) lt.eq 5 V(T)$ and $B(c^((B))) lt.eq 10 V(T)$.
  2. *(Log-free excess)*
     $ epsilon(c^((B))) lt.eq (V(T))/T (1 + (H_(L-1))/(2T) + 4(1 + 1/(2T)) log 2) lt.eq (2 + 9/2 log 2) (V(T))/T approx 5.119 (V(T))/T. $ <eq:varB-eps>
]

#proof[
  *Two-sided balance bound on $Delta_T$ and uniform bound on $F_T$.* For almost every $u in (1, T)$, put $k := floor(L/u) in {q, dots, L - 1}$, so $ceil(L/u) = k + 1$. Because $L = q T$, we have the exact identity $floor(T/u) = floor(k/q)$, and elementary integer division gives
  $ floor(k/q) lt.eq k/q lt.eq (k+1)/q lt.eq floor(k/q) + 1. $
  Subtracting the Möbius identity $integral_1^T floor(T/u) d G(u) = g(T) = 0$ (from @eq:g-floor-G at $t = T gt.eq 4$) from $Delta_T = integral_1^T ((k+1)/q) d G_+(u) - integral_1^T (k/q) d G_-(u)$ yields
  $ Delta_T = integral_1^T ((k+1)/q - floor(k/q)) d G_+(u) - integral_1^T (k/q - floor(k/q)) d G_-(u). $
  Since both integrands lie in $[0, 1]$ and $d G_+, d G_-$ have total masses $P(T), Q(T)$, it follows immediately that
  $ -Q(T) lt.eq Delta_T lt.eq P(T) $ <eq:delta-bounds>
  (note that when $q = 1$, $k/q = floor(k/q)$ recovers the exact identity $Delta_T = P(T)$ of Theorem 2A). Because $F_T$ is balanced, Proposition 2.3(1) gives
  $ F_T (t) = -integral_1^T {a_+^((B))(u) t} d G_+(u) + integral_1^T {a_-^((B))(u) t} d G_-(u) + Delta_T {t/T}. $
  The three terms lie in $[-P(T), 0]$, $[0, Q(T)]$, and $[-Q(T), P(T)]$ respectively (using @eq:delta-bounds and ${t/T} in [0, 1)$), so
  $ -V(T) lt.eq F_T (t) lt.eq V(T) quad "for all" t in RR. $ <eq:FT-bounds>

  *Global majorization and complexity.* On $(0, T)$, $floor(t/T) = 0$ and $R(t) gt.eq 0$, so $f_T^((B))(t) gt.eq F_T (t) gt.eq integral_1^T floor(t/u) d G(u) = g(t)$. On $[T, L)$, @eq:FT-bounds and Lemma 3.1(2) ensure $f_T^((B))(t) = F_T (t) + R(t) gt.eq -V(T) + V(T) = 0 = g(t)$. Periodicity reduction (Proposition 2.3(2)) establishes $c^((B)) in calC(g)$. Using @eq:delta-bounds, $K(F_T) = Delta_T + Q(T) - P(T) lt.eq Q(T) lt.eq V(T)$ and $B(F_T) lt.eq P(T) + Q(T) + |Delta_T| lt.eq V(T) + max(P(T), Q(T)) lt.eq 2 V(T)$. Adding Lemma 3.1(1) for even $q = 2T$ ($K(R) = 4 V(T)$, $B(R) = 8 V(T)$) yields $K(c^((B))) lt.eq 5 V(T)$ and $B(c^((B))) lt.eq 10 V(T)$.

  *Log-free excess.* Split $epsilon(c^((B))) = integral_0^T (F_T - g) t^(-2) d t + integral_T^infinity F_T (t) t^(-2) d t + integral_0^infinity R(t) t^(-2) d t$:
  - On $(0, T) subset (0, L]$, grouping by $k = floor(L/u) in {q, dots, L - 1}$ and applying the harmonic threshold identity on $(0, L]$ bounds $integral_0^T (F_T - g) t^(-2) d t lt.eq H_(L-1) V(T) / L = (H_(L-1)/(2T)) (V(T)/T)$.
  - On $[T, infinity)$, @eq:FT-bounds gives $integral_T^infinity F_T (t) t^(-2) d t lt.eq V(T)/T$.
  - By Lemma 3.1(3), $R$ contributes $(4 V(T) log 2)/T (1 + 1/(2T))$.
  Summing the three terms yields the first inequality in @eq:varB-eps. By Cauchy--Schwarz, $H_L^2 lt.eq L sum_(j=1)^L j^(-2) lt.eq 2 L = 4 T^2$, so $H_(L-1) lt.eq H_L lt.eq 2T$, whence $H_(L-1)/(2T) lt.eq 1$, while $4(1 + 1/(2T)) lt.eq 9/2$ for $T gt.eq 4$, establishing the uniform constant $2 + 9/2 log 2 approx 5.119$.
]

== Scaling Equivalence

Let $M(x) := sum_(1 lt.eq n lt.eq x) mu(n)$ denote the Mertens function and $Theta := sup {Re rho : zeta(rho) = 0, 0 < Re rho < 1} in [1/2, 1]$. For $m > 0$, define the *inverse variational scales* and *raw-complexity infima*
$ X_(min,K)(m) := inf {X > 0 : calE_K (X) lt.eq 1/m}, quad X_(min,B)(m) := inf {X > 0 : calE_B (X) lt.eq 1/m}, $ <eq:Xmin>
$ kappa_K (m) := inf {K(c) : c in calC(g), thin epsilon(c) lt.eq 1/m}, quad kappa_B (m) := inf {B(c) : c in calC(g), thin epsilon(c) lt.eq 1/m}. $ <eq:kappa>

#theorem("3", title: "Exact variational scaling law")[
  1. *(Conditional Mertens-to-frontier power bound; power bounds kernel-checked in Lean, logarithmic consequences derived below)* Suppose $theta in [1/2, 1)$ and $M(x) = O_eta (x^(theta + eta))$ for every $eta > 0$. Then for every $eta > 0$ there exist $C'_eta, C''_eta > 0$ such that $V(T) lt.eq C'_eta T^(theta + eta)$ for all $T gt.eq 4$ and $calE_B (X) lt.eq C''_eta X^(theta - 1 + eta)$ for all $X gt.eq 4$. Consequently,
     $ limsup_(X arrow.r infinity) (log calE_K (X))/(log X) lt.eq limsup_(X arrow.r infinity) (log calE_B (X))/(log X) lt.eq theta - 1. $ <eq:thm3-upper>
  2. *(Unconditional zero lower bound; power bound kernel-checked in Lean, logarithmic consequence derived below)* For every nontrivial zero $rho$ of $zeta(s)$, there exists $c_0 > 0$ such that $calE_K (X) gt.eq c_0 X^(Re rho - 1)$ for all $X > 0$, and consequently
     $ liminf_(X arrow.r infinity) (log calE_B (X))/(log X) gt.eq liminf_(X arrow.r infinity) (log calE_K (X))/(log X) gt.eq Re rho - 1. $ <eq:thm3-lower>
  3. *(Exact scaling law via Littlewood--Titchmarsh; paper deduction)* Combining (1)--(2) with Littlewood's zero-free-half-plane reciprocal-zeta bound and Perron inversion (extending the RH proof in Titchmarsh @titchmarsh1986theory, §14.2 and Theorem 14.25(C), to arbitrary $Theta in [1/2, 1)$), we obtain unconditionally
     $ lim_(X arrow.r infinity) (log calE_K (X))/(log X) = lim_(X arrow.r infinity) (log calE_B (X))/(log X) = Theta - 1. $ <eq:thm3-exact>
     In particular, the Riemann Hypothesis ($Theta = 1/2$) is equivalent to $lim_(X arrow.r infinity) (log calE_K (X))/(log X) = -1/2$, equivalently $X_(min,K)(m) = m^(2 + o(1))$ (or $X_(min,B)(m) = m^(2 + o(1))$), and equivalently $kappa_K (m) = m^(1 + o(1))$ (or $kappa_B (m) = m^(1 + o(1))$).
]

#proof[
  (1) By discrete Abel summation on @eq:sk, if $|M(i)| lt.eq A$ for all $i lt.eq T$, then $|sum_(a < n lt.eq b) mu(n)/n| lt.eq 2 A / (a + 1)$, yielding $|s_k| lt.eq 16 A / k$ for $1 lt.eq k lt.eq T$. Choosing $A = C_(eta/2) T^(theta + eta/2)$ and using $H_T lt.eq 1 + log T lt.eq (1 + 2/eta) T^(eta/2)$ gives $V(T) = sum_(k=1)^(T-1) |s_k| lt.eq C'_eta T^(theta + eta)$ for all $T gt.eq 4$. Evaluating Variant B (Theorem 2B) at $T = floor(X)$ for $X gt.eq 4$ (so $X lt.eq 2T$) gives
  $ calE_K (X) lt.eq calE_B (X) lt.eq (2 + 9/2 log 2) (V(T))/T + (10 V(T))/X lt.eq (2(2 + 9/2 log 2) + 10) C'_eta X^(theta - 1 + eta). $
  Taking logarithms, dividing by $log X$, and letting $X arrow.r infinity$ and $eta arrow.r 0^+$ yields @eq:thm3-upper.

  (2) Theorem 1(2) gives $calE_B (X) gt.eq calE_K (X) gt.eq c_0 X^(Re rho - 1)$ with $c_0 = |calM g(rho)| (beta/(1-beta))^(1-beta) > 0$; taking logarithms and letting $X arrow.r infinity$ yields @eq:thm3-lower.

  (3) If $Theta = 1$, @eq:thm3-lower over a sequence of zeros with $Re rho_j arrow.r 1$ forces both limits to equal $0 = Theta - 1$ (since $calE_K (X) lt.eq calE_B (X) = O(1)$ via $2times$ Chebyshev). If $Theta < 1$, then $zeta(s) != 0$ throughout the half-plane $Re s > Theta$; applying the Borel--Carathéodory and Hadamard three-circles argument of Titchmarsh @titchmarsh1986theory (§14.2) on $Re s > Theta$ yields $1/zeta(sigma + i t) lt.double_(delta, eta) (1 + |t|)^eta$ uniformly for $sigma gt.eq Theta + delta$ and every $delta, eta > 0$, after which Perron inversion (following the standard half-plane contour shift of @titchmarsh1986theory, Theorem 14.25(C), from $sigma > 1/2$ to $sigma > Theta$ for any $Theta in [1/2, 1)$) gives $M(x) = O_eta (x^(Theta + eta))$ for all $eta > 0$. Combining (1) at $theta = Theta$ with (2) over zeros approaching $Theta$ pinches both limits to $Theta - 1$.

  For the inverse-scale and raw-complexity equivalences with RH, note first that $calE_K (X)$ and $calE_B (X)$ are non-increasing in $X > 0$. If $Theta = 1/2$, then $calE_K (X) = X^(-1/2 + o(1))$ implies that for every $delta > 0$, sufficiently large $m$ satisfies $calE_K (m^(2 + delta)) lt.eq m^(-1)$ while $calE_K (m^(2 - delta)) > m^(-1)$; monotonicity forces $m^(2 - delta) lt.eq X_(min,K)(m) lt.eq m^(2 + delta)$, giving $X_(min,K)(m) = m^(2 + o(1))$ (and identically for $X_(min,B)(m)$). Conversely, for every nontrivial zero $rho = beta + i gamma$, Theorem 1(2) gives $calE_B (X) gt.eq calE_K (X) gt.eq c_rho X^(beta - 1)$, whence $X_(min,B)(m) gt.eq X_(min,K)(m) gt.eq (c_rho m)^(1/(1 - beta))$; thus either $X_(min,K)(m) = m^(2 + o(1))$ or $X_(min,B)(m) = m^(2 + o(1))$ excludes every zero with $beta > 1/2$ (including the case $Theta = 1$), and functional-equation symmetry forces RH. Similarly, for every zero $rho = beta + i gamma$, Theorem 1(1) gives $kappa_B (m) gt.eq kappa_K (m) gt.eq (beta |calM g(rho)|)^(1/(1-beta)) m^(beta/(1-beta))$; in particular $rho_1$ gives $kappa_B (m) gt.eq kappa_K (m) gt.eq ((|calM g(rho_1)|^2) / 4) m$, while any zero with $beta > 1/2$ has $beta/(1 - beta) > 1$ and contradicts $kappa_K (m) = m^(1 + o(1))$ (and $kappa_B (m) = m^(1 + o(1))$). Under RH, for any $delta > 0$ and sufficiently large $m$ we have $calE_B (m^(2 + delta)) < 1/m$, so there exists $c in calC(g)$ with $epsilon(c) + B(c)/m^(2 + delta) < 1/m$, giving $epsilon(c) < 1/m$ and $K(c) lt.eq B(c) lt.eq m^(1 + delta)$, hence $kappa_K (m) = m^(1 + o(1))$ and $kappa_B (m) = m^(1 + o(1))$.
]

*Non-attainment over rational certificates.* For any positive rational $m in QQ_(>0)$ with $m > 8 / (|calM g(rho_1)|^2) approx 5042$ (respectively $m > 40 / (|calM g(rho_1)|^2) approx 25211$), the infimum $kappa_K (m)$ (respectively $kappa_B (m)$) is never attained in $calC(g)$: Theorem 1(3) forces $K(c) > 2$ (respectively $B(c) > 10$) for every feasible $c$, while $e^(epsilon(c)) = (1/2) product_i a_i^(c_i a_i)$ is algebraic whereas $e^(1/m)$ is transcendental by Hermite--Lindemann, guaranteeing strict slack $epsilon(c) < 1/m$. Because $calC(g)$ is convex, $epsilon$ and $K$ are affine/linear, and $B$ is convex, taking a sufficiently small positive rational convex combination with the $2times$ Chebyshev certificate ($K = 2, B = 10$) preserves $epsilon < 1/m$ while strictly decreasing the relevant objective ($K$ when $K(c) > 2$, and $B$ when $B(c) > 10$).

// =========================================================================
= Factorial Ratios
// =========================================================================

#corollary("4", title: "Direct factorial integrality and Chebyshev prime-power bounds")[
  Let $c = {(a_i, c_i)}_(i=1)^m in calC(g)$ and let $D in ZZ_(>0)$ satisfy $D c_i in ZZ$ for all $i$. Define $N_n (c) := product_(i=1)^m floor(a_i n)!^(D c_i)$ for $n in ZZ_(gt.eq 1)$. Then:
  1. *(Adelic integrality)* For every prime $p$ and every $n gt.eq 1$,
     $ v_p (N_n (c)) = D sum_(j gt.eq 1) f_c (n / p^j) gt.eq D sum_(j gt.eq 1) g(n / p^j) gt.eq 0, $
     hence $N_n (c) in ZZ_(>0)$.
  2. *(Direct Chebyshev prime-power bound)* With explicit Stirling constant $C_"Stirl" = 3$, for every integer $n gt.eq 1$,
     $ 1/n sum_(p lt.eq n) g(n/p) log p lt.eq 1/n sum_(p^j lt.eq n) g(n/p^j) log p lt.eq (log N_n (c))/(D n) lt.eq log 2 + epsilon(c) + (3 B(c) log(2 n))/n. $ <eq:cor4>
]

#proof[
  (1) By Legendre's formula, $v_p (m!) = sum_(j gt.eq 1) floor(m / p^j)$. Using the floor composition identity $floor(floor(a_i n) / p^j) = floor(a_i n / p^j)$ (valid because $p^j in ZZ_(>0)$), we obtain
  $ v_p (N_n (c)) = D sum_(j gt.eq 1) sum_(i=1)^m c_i floor(a_i (n / p^j)) = D sum_(j gt.eq 1) f_c (n / p^j) gt.eq D sum_(j gt.eq 1) g(n / p^j) gt.eq 0. $
  (2) Summing $v_p (N_n (c)) log p$ over all primes $p lt.eq n$ gives the middle inequality in @eq:cor4, while dropping $j gt.eq 2$ yields the first inequality. For the upper bound, elementary induction gives $1 lt.eq log(m!) - (m log m - m) lt.eq 1 + log m$ for all $m gt.eq 1$; combined with the mean-value bounds on $x mapsto x log x - x$ across $[floor(x), x]$ (and direct verification on $(0, 1)$ where $floor(x)! = 1$), this yields the uniform bound $|log(floor(x)!) - (x log x - x)| lt.eq 3 log(2n)$ for all $x in (0, n]$ and $n gt.eq 1$. Applying this to $x_i = a_i n$ and using balance $sum_i c_i a_i = 0$ cancels both the $(n log n)$ and $(-n)$ leading terms, leaving
  $ (log N_n (c))/(D n) = sum_(i=1)^m c_i a_i log a_i + R_n, quad |R_n| lt.eq (3 B(c) log(2n))/n. $
  Substituting $sum_i c_i a_i log a_i = log 2 + epsilon(c)$ from Lemma 2.4(2) completes the proof.
]

#remark("5", title: "Comparison with periodic orbits and unit-distance Smith saving")[
  Corollary 4 connects our spectral cost law to two contemporary viewpoints discussed in the literature @deninger2023primes @eto2026reading:
  1. *Prime-power periodic orbits (Deninger).* In @eq:cor4, the middle term $(1/n) sum_(p^j lt.eq n) g(n/p^j) log p$ can be read as the smoothed prime-power orbit sum $sum_(gamma) g(n / N(gamma)) (log N(gamma_0))/n$ (summed over primitive orbits $p$ and their $j$-fold iterates $p^j$, weighting each by $log p$). Driving the Stirling ceiling $log 2 + epsilon(c)$ toward the true prime-orbit density $log 2$ therefore carries the unavoidable spectral cost $epsilon(c)^beta K(c)^(1-beta) gt.eq beta |calM g(rho)|$ of Theorem 1.
  2. *Unit-distance Smith saving (arithmetic tensor geometry).* For an $r$-component tuple of positive integers with $p$-adic valuations $(a_1, dots, a_r) = (v_p (m_1), dots, v_p (m_r)) in ZZ_(gt.eq 0)^r$, define the unit-distance log-mean Smith saving (as discussed in @eto2026reading, Example 5.2) by $S_p (a_1, dots, a_r) := -log((1/r) sum_(k=1)^r p^(-a_k))$. By Jensen's inequality (equivalently AM--GM for the convex function $x mapsto -log x$),
     $ S_p (a_1, dots, a_r) = -log(1/r sum_(k=1)^r p^(-a_k)) lt.eq (log p)/r sum_(k=1)^r a_k, $
     with equality if and only if $a_1 = dots = a_r$ (the inequality direction is kernel-checked in `FactorialPrime.lean`; the equality characterization is immediate from strict concavity of $log$). Applied to a tuple of factorial-ratio realizations $(N_(n_1)(c), dots, N_(n_r)(c))$ with valuations $a_k = v_p (N_(n_k)(c))$, the linear Legendre valuation average $(log p)/r sum_k a_k$ (each term globally governed by @eq:cor4) is always an *upper bound* on the unit-distance Smith saving $S_p$, rather than a lower bound. We state this exact inequality direction explicitly to avoid overclaiming a converse rigidity bridge to the full multi-distance ATG framework.
]

// =========================================================================
= Planted and Real Zeros
// =========================================================================

To verify that Theorem 1's exponent $beta - 1$ is genuinely sharp (and that no hidden artifact of our proof forces $-1/2$ independently of zero locations), we analyze a compact-generator family with an explicitly planted complex Mellin zero (contrasting the critical-line case $b = 4, beta = 1/2$ against the off-line case $b = 8, beta = 3/4$), together with a contrasting real-zero obstruction.

#theorem("5", title: "Planted zero control and exact exponent shift")[
  For $b in (1, 16)$, define the compactly supported generator $K_b (t) := g(t) + b g(t/16)$ and the complex point
  $ rho_b := (log b + i pi)/(log 16), quad beta_b := Re rho_b = (log b)/(log 16) in (0, 1). $
  Then:
  1. *(Planted Mellin zero)* $calM K_b (s) = (1 + b dot 16^(-s)) calM g(s)$ for all $Re s > 0$, and $calM K_b (rho_b) = 0$.
  2. *(Exact telescoping majorants)* For every odd integer $n gt.eq 1$, the finite linear combination $F_(b,n)(t) := sum_(j=0)^(n-1) (-b)^j K_b (t / 16^j)$ satisfies the exact identity
     $ F_(b,n)(t) = g(t) + b^n g(t / 16^n) gt.eq g(t) quad (t > 0), $ <eq:telescope>
     with exact excess $epsilon_(b,n) := integral_0^infinity (F_(b,n) - g) t^(-2) d t = (b/16)^n log 2$ and exact supremum height $K_(b,n) := sup_(t > 0) (F_(b,n)(t) - g(t)) = 2 b^n$.
  3. *(Matching two-sided bounds)* Every finite positive-dilation combination $F(t) = sum_i c_i K_b (t/a_i)$ ($a_i gt.eq 1$) majorizing $g$ with $0 lt.eq F - g lt.eq K$ obeys the bathtub spectral lower bound $epsilon(F)^(beta_b) K^(1-beta_b) gt.eq beta_b |calM g(rho_b)|$. At the theorem scale $X_n := 16^n$,
     $ C_b X_n^(beta_b - 1) lt.eq epsilon_(b,n) + (K_(b,n))/(X_n) = (log 2 + 2) X_n^(beta_b - 1), $
     where $C_b := |calM g(rho_b)| (beta_b / (1 - beta_b))^(1 - beta_b) > 0$. More strongly, writing $K(F) := sup_(t > 0) (F(t) - g(t))$, for every $X gt.eq 16$ the infimum variational cost over finite positive-dilation combinations $F(t) = sum_i c_i K_b (t/a_i)$ ($a_i gt.eq 1$) majorizing $g$ satisfies the uniform two-sided bound
     $ C_b X^(beta_b - 1) lt.eq inf_(F gt.eq g) (epsilon(F) + (K(F))/X) lt.eq 256 (log 2 + 2) X^(beta_b - 1). $ <eq:planted-two-sided>
     In particular, shifting $b = 4$ ($beta_4 = 1/2$) to $b = 8$ ($beta_8 = 3/4$) shifts the exact variational exponent from $-1/2$ to $-1/4$.
]

#proof[
  (1) By scaling $t mapsto t/16$, $calM(g(dot / 16))(s) = 16^(-s) calM g(s)$, and $16^(-rho_b) = exp(-log b - i pi) = -b^(-1)$, so $1 + b dot 16^(-rho_b) = 0$.
  (2) Writing $(-b)^j K_b (t/16^j) = (-b)^j g(t/16^j) - (-b)^(j+1) g(t/16^(j+1))$ telescopes the sum to $g(t) - (-b)^n g(t/16^n) = g(t) + b^n g(t/16^n)$ because $n$ is odd. Nonnegativity of $g$ implies $F_(b,n) gt.eq g$, and scaling gives $epsilon_(b,n) = b^n 16^(-n) calM g(1) = (b/16)^n log 2$ and $sup_(t > 0) b^n g(t/16^n) = 2 b^n$ (attained at $t = 2 dot 16^n$).
  (3) Since $calM F(rho_b) = (sum_i c_i a_i^(-rho_b)) calM K_b (rho_b) = 0$, the remainder $h = F - g$ satisfies $calM h(rho_b) = -calM g(rho_b)$, and Lemma 2.5 + weighted AM--GM give the lower bound; direct substitution of $X_n = 16^n$ and $16^(n beta_b) = b^n$ gives $(b/16)^n log 2 + 2 b^n / 16^n = (log 2 + 2) (16^n)^(beta_b - 1)$. For arbitrary $X gt.eq 16$, selecting the largest odd $n gt.eq 1$ with $16^n lt.eq X$ ensures $X lt.eq 256 dot 16^n$, yielding @eq:planted-two-sided.
]

#proposition("6", title: "Real-zero impossibility obstruction")[
  1. *(Bounded convergent-kernel obstruction)* Let $Phi$ be a real-valued measurable kernel on $(0, infinity)$ and $sigma_0 in (0, 1)$ a *real* point such that $integral_0^infinity |Phi(t)| t^(-sigma_0 - 1) d t < infinity$ and $integral_0^infinity Phi(t) t^(-sigma_0 - 1) d t = 0$. Then no finite linear combination $f(t) = sum_(i=1)^m c_i Phi(a_i t)$ ($a_i > 0$) that is bounded on $(0, infinity)$ and vanishes on $(0, 1)$ can satisfy $f(t) gt.eq g(t)$ for all $t > 0$.
  2. *(Balanced floor-subspace corollary)* Define $N_8 (t) := floor(t) - 8 floor(t/16)$. No *balanced* finite linear combination $f(t) = sum_(i=1)^m c_i N_8 (a_i t)$ ($a_i in (0, 1] inter QQ$, $sum_(i=1)^m c_i a_i = 0$) can satisfy $f(t) gt.eq g(t)$ for all $t > 0$.
]

#proof[
  (1) Suppose for contradiction that $h(t) := f(t) - g(t) gt.eq 0$ for all $t > 0$. Since $f$ and $g$ are bounded and vanish on $(0, 1)$, their Mellin transforms converge absolutely on $Re s > 0$, and $calM f(sigma_0) = (sum_i c_i a_i^(sigma_0)) calM Phi(sigma_0) = 0$. Because $sigma_0 in RR$ and $h(t) gt.eq 0$,
  $ 0 lt.eq integral_0^infinity h(t) t^(-sigma_0 - 1) d t = calM h(sigma_0) = calM f(sigma_0) - calM g(sigma_0) = -integral_1^4 g(t) t^(-sigma_0 - 1) d t < 0, $
  a contradiction.

  (2) Note that $N_8 (t) = (1/2) t + O(1)$ is unbounded, so its ordinary Mellin integral diverges at $s = 3/4$ (and without balance, $2 N_8 (t)$ easily majorizes $g(t)$ with linear growth). Under the balance hypothesis $sum_i c_i a_i = 0$, however, $f(t) = sum_i c_i floor(a_i t) - 8 sum_i c_i floor((a_i / 16) t)$ is itself a balanced floor certificate on $(0, 1] inter QQ$, hence bounded and vanishing on $(0, 1)$. By Lemma 2.4(1), its Mellin transform in $0 < Re s < 1$ equals
  $ calM f(s) = (zeta(s))/s (1 - 8 dot 16^(-s)) sum_(i=1)^m c_i a_i^s, $
  which vanishes at the real point $sigma_0 = 3/4$ (where $calM g(3/4) approx 0.818175 > 0$). The same positivity contradiction $0 lt.eq calM (f - g)(3/4) = -calM g(3/4) < 0$ follows.
]

Proposition 6 sharpens the distinction between real and complex zeros in one-sided approximation: a *real* critical-strip zero (excluded for $zeta(s)$ since $zeta(sigma) < 0$ on $(0, 1)$, though closely related to Landau--Siegel obstructions for Dirichlet $L$-functions) makes balanced global majorization completely impossible, whereas *complex* zeros $rho = beta + i gamma$ ($gamma != 0$) allow majorization by phase cancellation in $t^(-i gamma)$ while imposing the exact quantitative power-law barrier $X^(beta - 1)$ of Theorems 1 and 5.

On the specific finite grid $L = 16$ ($f(t) = S(t) - 8 S(t/16)$ where $S(t) = sum_(m=1)^(16) c_m floor(m t / 16)$ and $sum_(m=1)^(16) m c_m = 0$), there is also an elementary two-point proof of impossibility: balance gives $S(32) = 2 sum_(m=1)^(16) m c_m = 0$ while $S(1/8) = 0$; majorization at $t = 2$ forces $S(2) = f(2) gt.eq g(2) = 2$, whence $f(32) = S(32) - 8 S(2) lt.eq -16 < 0 = g(32)$, a direct contradiction.

// =========================================================================
= Formal Verification
// =========================================================================

To guarantee mathematical accuracy across both the analytic theorems and the compositional mechanism design, we combine two distinct formal verification layers with clearly delineated scopes.

== Lean 4 Core

The analytic, combinatorial, and factorial-ratio core is formalized in Lean 4 (`v4.33.1`, Mathlib) across eight modular source files plus a root import (`SpectralCost.lean`) and axiom-audit harness (`AxiomAudit.lean`), totaling *3,127 lines of Lean code*, *213 publicly audited theorems and lemmas* (plus 11 private auxiliary lemmas, 224 proved results total). Independent verification confirms:
- `lake build` compiles cleanly (3,679 jobs, zero errors);
- `lake env lean AxiomAudit.lean` audits all 213 public theorems and lemmas and reports axioms contained in `{propext, Classical.choice, Quot.sound}` (212 using all three standard Mathlib axioms and 1 using `{propext, Quot.sound}`), with zero `sorry`, zero `admit`, and zero custom axioms;
- `lake env leanchecker SpectralCost` completes independent standalone kernel replay with exit code `0`;
- a comment-aware lexical scan across all ten `.lean` files finds zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`, or `partial`.

@tab:lean summarizes the module inventory and formalization boundaries. Explicitly, the following paper deductions lie *outside* Lean 4 and are proved directly in the text: (i) the logarithmic `limsup`/`liminf` passage, Littlewood--Titchmarsh invocation, $X_(min)$/$kappa$ equivalences, and non-attainment remark in Theorem 3 @titchmarsh1986theory (Lean kernel-checks the underlying power bounds `theorem3_conditional`, `zero_lower_bound`, and `critical_line_bound` in `Exponent.lean`), (ii) the equality characterization of Jensen's inequality in Remark 5 (the inequality direction `smith_pressure_le_avg_val` is kernel-checked in `FactorialPrime.lean`), (iii) Proposition 6 and its $L = 16$ two-point contradiction, and (iv) the finite-grid Möbius jump-inversion bound $B(c) lt.eq Sigma(L) K(c)$ used in Section 7.2. Moreover, while Definition 2.2 uses canonical distinct frequencies, `Certificate.lean` permits indexed families with potentially repeated frequencies and computes the unmerged $ell^1$ sum; merging equal frequencies leaves $f_c$, $epsilon(c)$, and $K(c)$ unchanged and cannot increase $B(c)$ by the triangle inequality, so every Lean lower and upper bound transfers directly to canonical certificates. Conversely, `PlantedZero.lean` formalizes the stronger uniform frontier bound @eq:planted-two-sided (`planted_two_sided`) for every $X gt.eq 16$.

#figure(
  table(
    columns: (auto, auto, auto, 1fr),
    align: (left, right, right, left),
    stroke: none,
    table.hline(stroke: 1.0pt),
    table.header(
      [Lean 4 Module], [LOC], [Public Thms/Lems], [Formalized Content],
    ),
    table.hline(stroke: 0.6pt),
    [`Spline.lean`],          [131], [9],  [Canonical spline $g$, $integral g/t^2 = log 2$, $calM g(s)$ & strip nonvanishing],
    [`Bathtub.lean`],         [125], [5],  [Sharp bathtub (`bathtub_bound`), `weighted_am_gm_cost`, `half_cost`],
    [`Certificate.lean`],     [517], [47], [Antisymmetry, linear height $K(c)$, Mellin continuation, Theorem 1],
    [`SinglePeriod.lean`],    [797], [59], [Möbius inversion, unified `delta_bounds`, Variant A (Theorem 2A)],
    [`CarryRefinement.lean`], [489], [36], [Block carry-cover (`carry_cover_quarter`), Variant B (Theorem 2B)],
    [`Exponent.lean`],        [238], [15], [Abel summation & power bounds underlying Theorem 3(1)--(2)],
    [`FactorialPrime.lean`],  [312], [20], [Legendre integrality, $C_"Stirl" = 3$ bound (Cor. 4), Remark 5 Jensen],
    [`PlantedZero.lean`],     [280], [22], [Compact generator $K_b$, `planted_two_sided` ($X gt.eq 16$), $-1/2 arrow.r -1/4$],
    [`SpectralCost.lean` + `AxiomAudit.lean`], [238], [n/a], [Root aggregation and `#print axioms` audit of all 213 public theorems and lemmas],
    table.hline(stroke: 0.6pt),
    [*Total*], [*3,127*], [*213*], [*`lake build` + `leanchecker` PASS; axioms $subset.eq$ `{propext, choice, Quot}`*],
    table.hline(stroke: 1.0pt),
  ),
  caption: [Lean 4 (`v4.33.1`) formalization audit across all modules of `SpectralCost` (plus 11 private auxiliary lemmas). All 213 public theorems and lemmas pass `lake build`, `#print axioms`, and standalone `leanchecker` kernel replay with zero `sorry` or non-standard axioms.],
) <tab:lean>

== FormalGen Contracts

Complementing the analytic formalization in Lean `v4.33.1`, we instantiate the upstream FormalGen categorical verification framework @marom2026formalgen (Lean `v4.12.0` + `StaticFamily`, summarized in @fig:formalgen) to verify the *algebraic, domain-preservation, and categorical contract composition* linking Möbius variation parameters $(P, Q, V)$ to the variational envelopes $(E_K, E_B)$ and to audit the typed substitution crossover from Variant A to Variant B. The archived FormalGen receipts record top-level `source_sha256` (`f206dcb1837024e258f65faaac5a313268b8c8644e7953d3658b4bfa0f10eb4e`) over the serialized source bundle constructed around the locked `v1.0.2` manuscript source (`c4aefe8c34e24e2aed7211c14d3f11725ea68797a156f2559eb6f8086880d304`; all mathematical statements, proofs, and constants are unchanged in `v1.1.0`). To be explicit about scope: these `StaticFamily` certificates verify validity preservation, expression definedness, algebraic equality to frozen endpoint formulas, and functorial commutation on real-valued parameter records (taking $H_(T-1), H_(L-1), log 2$, and upper-bound constants $5V, 10V$ as typed interface parameters whose analytic derivations from floor functions and Möbius inversion are proved separately in Lean `v4.33.1`):

1. *Parent A (`parent_a_single_period`):* A 6-object, 5-map pipeline (`mobius_variation_input` $arrow.r$ `variation_profile` $arrow.r$ `signed_grid_state` $arrow.r$ `balanced_single_period` $arrow.r$ `periodicity_certificate` $arrow.r$ `variational_envelope`). Including the contract invariant `B_budget >= K_height` on `balanced_single_period` and `periodicity_certificate` (ensuring $E_B gt.eq E_K$ downstream) and applying FormalGen's byte-preserving proof repair (`repair_proof`) to the two generated obligations left unproved by the initial auto-tactic (`candidate_equals_reference` and `family_commutes`), all *90* emitted declarations passed the Lean `v4.12.0` kernel and axiom audit with standard axioms `{Classical.choice, Quot.sound, propext}` only.
2. *Carry-Repair Donor (`carry_repair_donor`):* A 2-object, 1-map algebraic contract encoding Theorem 2B's log-free contract upper-bound parameters ($K = 5V$, $B = 10V$, $epsilon = (V/T)(1 + H_(L-1)/(2T) + 4(1 + 1/(2T)) log 2)$). All *40* declarations passed automatically with standard axioms only.
3. *Typed Crossover Child B (`child_b_two_scale_carry`):* Constructed by FormalGen's typed substitution `static_parent_crossover`, replacing `f_periodicity_bound` in Parent A with `[f_enter_two_scale, f_carry_repair_bound, f_exit_carry_cert]` inheriting `f_carry_repair_bound` verbatim from the Donor. Both `check_diagram_edit` and the Lean `v4.12.0` kernel accepted all *115* declarations (*245* kernel-audited declarations total across the three certificates, zero `sorry`, standard axioms only).
4. *Interface Screening & 12-Fault Heterogeneous Mutation Benchmark:* Direct numerical threshold enumeration across $T gt.eq 4$ in the suite script (at representative $Q/V = 0.5$, and independently confirmed at the same threshold using exact Möbius $Q(T)/V(T)$) identifies the worst-case upper-bound crossover at *$T = 20$*, where Variant B's log-free excess coefficient drops strictly below Variant A's harmonic bound $H_(T-1) + Q/V$. Auxiliary Z3 `QF_LRA` interface checks confirm pipeline satisfiability (`SAT`), structural inconsistency when omitting the balance atom before periodicity (`UNSAT`), illustrative constant/sign sanity checks, and the rising-spline left-endpoint verification trap (explicit counterexample witness $t = 7/4 in [1, 2)$). Finally, a heterogeneous 12-fault mutation benchmark (combining exact rational breakpoint sweeps on real $T = 16$ Variant A and $T = 8$ Variant B certificates, exact balance/denominator/Legendre checks, floating-point Jensen and Mellin checks, and Z3 domain contradictions) achieved *12/12 detections (0 false accepts)* on the twelve selected faults (@fig:formalgen, panel b). Notably, testing an intermediate carry weight of $0.1 V / q$ at $T = 8$ produced a distinct valid certificate with smaller excess and complexity (demonstrating that the universal $4 V / q$ carry constant is conservative by more than an order of magnitude at small $T$), whereas $0.001 V / q$ genuinely breaks majorization (minimum margin $approx -0.7992$) and is caught immediately by the exact left-limit sweep.

#figure(
  image("figures/fig4_formalgen_architecture_and_mutations.pdf", width: 100%),
  caption: [*(a)* FormalGen `StaticFamily` typed crossover grafting the binary carry-cover donor (`40` audited Lean `v4.12.0` declarations) into Parent A (`90` declarations) to produce Child B (`115` declarations), all passing with standard axioms only. *(b)* Heterogeneous 12-fault mutation benchmark (`12/12` detected, `0` false accepts), including `F06` where naive integer-endpoint checking false-accepts while exact left-limit breakpoint verification catches the rising-spline violation on $1 lt.eq t < 2$.],
) <fig:formalgen>

// =========================================================================
= Computational Experiments
// =========================================================================

All primal certificates are constructed in memory as exact rational numbers (`fractions.Fraction`) and verified without floating-point trust on feasibility using exact incremental left-limit breakpoint sweeps over the partition merging the jump points of $f_c$ with the spline knots ${1, 2, 4}$ (checking $f_c (t_r) gt.eq max(g(t_r), g(t_(r+1)))$ on every interval $[t_r, t_(r+1))$, which is necessary and sufficient because $g$ is affine between its knots). A representative archive of 26 exact rational coefficient vectors is persisted to disk for blind audit (7 Variant A, 6 Variant B, the $2times$ Chebyshev anchor, and 12 of the 92 LP primals including both $X = 1536$ certificates, while oversized rational summary strings for Variant B at $T gt.eq 96$ are abbreviated after full in-memory exact evaluation). Exact verification coverage is as follows:
- *Variant A (E1):* full-period $[0, T)$ exact breakpoint verification across all 14 horizons $T in [4, 512]$ (up to 79,852 breakpoints at $T = 512$);
- *Variant B (E1):* full-period $[0, 2T^2)$ exact verification across all five horizons $T in {4, 8, 12, 16, 24}$ (up to 403,596 breakpoints at $T = 24$), exact $[0, 32)$ sweep plus 25 exact rational tail probes at $T = 32$, and exact support $[0, 4)$ sweep plus 25 exact rational tail probes across $T in {48, 64, 96, 128, 192, 256}$ (where Theorem 2B guarantees $f_T^((B)) gt.eq 0$ analytically on $[T, L)$);
- *Grid-restricted LP frontier (E2):* full-period $[0, L)$ exact in-memory verification on all 92 reconstructed rational primal certificates ($L in {60, 120}$, 23 scales $X in [4, 32768]$, both $K$ and $B$ objectives), plus the $2times$ Chebyshev anchor ($L = 30$).

Real-valued excesses $epsilon(c)$, Riemann zeros $rho_1, dots, rho_50$, and outward-rounded residual-corrected LP dual lower bounds (for both $calE_K$ and $calE_B$) were enclosed in 80-decimal-digit Arb ball arithmetic (`python-flint`) in *Oracle A*, while *Oracle B* (`PARI/GP` + `mpmath` at 80 digits + `Z3 QF_LRA`) audited the six independent verification categories listed in @tab:oracleb (evaluating an independent truncated-integral relaxation in `Z3 QF_LRA` rather than replaying Oracle A's internal dual multipliers).

== E1: Constructive Scaling

@tab:e1 and @fig:crossover compare Variant A ($T in [4, 512]$) against Variant B ($T in [4, 256]$, $L = 2T^2$ up to 131,072).

#figure(
  table(
    columns: 9,
    align: (right, right, right, right, right, right, right, right, right),
    stroke: none,
    table.hline(stroke: 1.0pt),
    table.header(
      [$T$], [$V(T)$], [$K_A / V$], [$B_A / V$], [$epsilon_A$], [$(T epsilon_A) / V$], [$K_B / V$], [$epsilon_B$], [$(T epsilon_B) / V$],
    ),
    table.hline(stroke: 0.6pt),
    [4],   [6.667],  [0.7000], [1.3000], [1.329661], [0.7978], [4.3459], [5.591247], [3.3547],
    [8],   [8.648],  [0.6244], [1.0870], [1.160306], [1.0734], [4.1415], [3.326691], [3.0776],
    [16],  [11.188], [0.5417], [1.3272], [0.861893], [1.2326], [4.0390], [2.035420], [2.9108],
    [32],  [14.613], [0.5052], [1.3171], [0.612382], [1.3410], [4.0159], [1.298199], [2.8429],
    [64],  [19.048], [0.5006], [1.2517], [0.430836], [1.4476], [4.0013], [0.834090], [2.8025],
    [128], [25.506], [0.5061], [1.1883], [0.302068], [1.5159], [4.0048], [0.556380], [2.7922],
    [256], [35.729], [0.4880], [1.1698], [0.209227], [1.4991], [3.9996], [0.387904], [2.7794],
    [512], [49.580], [0.5197], [1.1239], [0.152388], [1.5737], [n/a],    [n/a],      [n/a],
    table.hline(stroke: 1.0pt),
  ),
  caption: [Selected horizons (8 of 14 Variant A and 7 of 12 Variant B horizons) of constructive scaling for Variant A (single-period harmonic, $L = T$) and Variant B (two-scale carry repair, $L = 2T^2$). All Variant A entries are full-period exact-breakpoint verified (up to 79,852 breakpoints at $T=512$); Variant B entries at $T = 128, 256$ are evaluated in Oracle A and satisfy Theorem 2B analytically.],
) <tab:e1>

#figure(
  image("figures/fig2_formalgen_crossover.pdf", width: 100%),
  caption: [*(a)* Theoretical worst-case normalized excess bounds cross at $T = 20$ (where Variant B's log-free bound overtakes Variant A's harmonic $H_(T-1) + Q/V$ bound), yet empirically Variant A's actual $(T epsilon_A) / V$ spans approximately $0.7978$--$1.5737$ across $T in [4, 512]$ (approximately $1.499$--$1.574$ for $T gt.eq 128$), well below Variant B's approximately $2.779$--$3.355$. *(b)* Exact height and $ell^1$-budget ratios $K/V$ and $B/V$ remain strictly inside their proved ceilings ($1, 2, 5, 10$).],
) <fig:crossover>

Three quantitative observations emerge from @tab:e1 and @fig:crossover:
1. *Wide separation between worst-case bounds and observed finite-horizon excess.* Although Variant B's *worst-case* theoretical excess coefficient drops strictly below Variant A's harmonic bound $H_(T-1) + Q/V$ at $T = 20$ (reaching $approx 3.81$ vs. $approx 6.33$ at $T = 192$), Variant A's *observed* normalized excess $(T epsilon_A) / V$ spans approximately $0.7978$--$1.5737$ across all 14 tested horizons $T in [4, 512]$ (approximately $1.499$--$1.574$ for $T gt.eq 128$, a factor of $approx 4.66times$ below its own worst-case ceiling of $approx 7.334$ at $T = 512$, and well below Variant B's $approx 2.779$ at $T = 256$). Both rounding-error integrands $floor(a_+(u) t) - floor(t/u)$ and $floor(t/u) - floor(a_-(u) t)$ are pointwise nonnegative; however, the worst-case bound replaces each $u$-bucket's actual integral by the uniform peak $H_(T-1) / T$ (attained only near $u arrow.r 1^+$), whereas most variation mass of $G$ lies at larger $u$ where $k = floor(T/u) lt.double T$ gives a much smaller factor $H_k / T$. Meanwhile, Variant B's binary carry-repair sum $R$ contributes $(4 log 2)(1 + 1/(2T)) (V / T) > (4 log 2) (V / T) approx 2.7726 (V / T)$ to the excess, and its observed total $(T epsilon_B)/V$ descends monotonically to $approx 2.7794$ at $T = 256$.
2. *Tight complexity ratios.* Across all 14 Variant A horizons, $K_A / V = Q / V$ spans approximately $0.4880$--$0.7000$ (settling near $0.50$ for $T gt.eq 32$, vs. ceiling $1$) and $B_A / V$ spans approximately $1.0870$--$1.3682$ (vs. ceiling $2$). Across all 12 Variant B horizons, $K_B / V$ spans approximately $3.9996$--$4.3459$ (hugging $4.00$ for $T gt.eq 48$, vs. ceiling $5$) and $B_B / V$ spans approximately $8.5169$--$8.9696$ (vs. ceiling $10$).
3. *Direct Corollary 4 verification.* For $T in {8, 16, 32}$ and $n in {200, 500, 1000}$, exact denominator clearance ($D = 105$, 45,045, and 4,512,611,027,925) confirmed $min_(p lt.eq n) v_p (N_n) gt.eq 0$ at every prime and verified the chain @eq:cor4 directly: for instance, at $T = 32, n = 1000$,
   $ 0.672384 approx 1/n sum_(p lt.eq n) g(n/p) log p &lt.eq 1/n sum_(p^j lt.eq n) g(n/p^j) log p approx 0.690915 \
     &lt.eq (log N_n)/(D n) approx 1.288335 lt.eq log 2 + epsilon(c_32) approx 1.305529. $

== E2–E3: LP Frontiers

Using `HiGHS 1.16.0` on exact left-limit breakpoint constraints over the grids $L = 60$ and $L = 120$ across 23 scale values spanning four decades ($X in [4, 32768]$), we reconstructed 92 exact rational feasible primal coefficient vectors (each verified over the full period $[0, L)$, adding a small exact rational repair pulse whenever float-to-rational rounding created a tiny feasibility deficit), and enclosed their transcendental objective values in 80-digit Arb ball arithmetic. To obtain rigorous finite-grid dual lower bounds without trusting floating-point solver tolerances, we evaluate the entire residual-corrected dual bound in 80-digit Arb before final directed `nextafter` rounding:
- For the $ell^1$-budget objective $calE_B$, any feasible $c$ improving on primal upper bound $U$ obeys $B(c) lt.eq X U$, giving an unconditional Arb dual lower bound with maximum $L = 120$ gap $lt.eq 8.57 times 10^(-9)$.
- For the height objective $calE_K$ on grid $1/L ZZ$, the right-minus-left jump of $f_c$ at $t = L/m$ equals $J_m = sum_(m divides j) c_j$ and satisfies $|J_m| lt.eq K(c)$ by Proposition 2.3(4). Möbius inversion on ${1, dots, L}$ yields $c_k = sum_(r lt.eq L/k) mu(r) J_(r k)$, hence $B(c) lt.eq Sigma(L) K(c) lt.eq Sigma(L) X U$ where $Sigma(L) := sum_(k=1)^L floor(L/k)$ ($Sigma(60) = 261$, $Sigma(120) = 602$). Subtracting $Sigma(L) X U dot max_m |r_m|$ inside 80-digit Arb (using the exact values $Sigma(60) = 261$ and $Sigma(120) = 602$) gives a rigorous finite-grid lower bound on $calE_K^((L))(X)$ with maximum $L = 120$ gap $lt.eq 3.46 times 10^(-8)$ (and $lt.eq 1.56 times 10^(-10)$ at $X = 1536$; stationarity residuals stay below $6.67 times 10^(-15)$).

#figure(
  image("figures/fig1_variational_frontier.pdf", width: 100%),
  caption: [Variational frontiers *(a)* $calE_K (X)$ and *(b)* $calE_B (X)$ across four decades $X in [4, 32768]$, comparing the $2times$ Chebyshev anchor ($L=30$, $K=2$, $B=10$, $epsilon approx 1.149437$), constructive envelopes for Variants A and B, reconstructed exact rational feasible grid-LP curves ($L=60, 120$; outward-rounded Arb primal--dual gap $lt.eq 3.46 times 10^(-8)$ on $calE_K$ and $lt.eq 8.57 times 10^(-9)$ on $calE_B$), and Theorem 1's unconditional spectral barrier $|calM g(rho_1)| X^(-1/2)$.],
) <fig:frontier>

#figure(
  table(
    columns: 7,
    align: (right, right, right, right, right, right, right),
    stroke: none,
    table.hline(stroke: 1.0pt),
    table.header(
      [$X$], [$calE_K^((60))(X)$], [$calE_K^((120))(X)$], [$K_(120)$], [$calE_B^((120))(X)$], [$B_(120)$], [Arb dual gap ($calE_B$)],
    ),
    table.hline(stroke: 0.6pt),
    [4],     [0.644162], [0.581475], [2.000], [1.773390], [6.000],  [$5.66 times 10^(-14)$],
    [16],    [0.269162], [0.206475], [2.000], [0.648390], [6.000],  [$2.12 times 10^(-14)$],
    [32],    [0.206662], [0.143975], [2.000], [0.438351], [9.829],  [$8.57 times 10^(-9)$],
    [128],   [0.159787], [0.097100], [2.000], [0.181576], [12.037], [$5.74 times 10^(-9)$],
    [512],   [0.148069], [0.085381], [2.000], [0.109475], [13.613], [$5.03 times 10^(-9)$],
    [2048],  [0.145139], [0.082451], [2.000], [0.088775], [14.686], [$4.85 times 10^(-9)$],
    [32768], [0.144223], [0.081536], [2.000], [0.081934], [15.029], [$4.80 times 10^(-9)$],
    table.hline(stroke: 1.0pt),
  ),
  caption: [Reconstructed feasible grid-LP costs (80-digit Arb enclosures of exact rational certificates) on $L = 60$ and $L = 120$, with outward-rounded Arb primal--dual gap upper bounds on $calE_B^((120))(X)$. Across all 23 scales, the reconstructed $L = 120$ height-objective certificates satisfy $2 < K < 2 + 1.20 times 10^(-7)$ (with $B approx 15.037$ and Möbius-corrected Arb primal--dual gap $lt.eq 3.46 times 10^(-8)$), while the separate $L = 120$ budget-objective certificates satisfy $6 < B < 6 + 10^(-7)$ for $X lt.eq 24$.],
) <tab:e2>

@fig:frontier and @tab:e2 reveal a striking pre-asymptotic regime: across all 23 sampled scales on $L = 120$, the reconstructed feasible height certificates satisfy $2 < K < 2 + 1.20 times 10^(-7)$ (indistinguishable from the pointwise lower bound $K gt.eq 2$ at displayed precision), while driving $epsilon$ down from $approx 1.149437$ ($2times$ Chebyshev, $L=30$) to $approx 0.144162$ ($L=60$) and $approx 0.081475$ ($L=120$, a $14.1times$ improvement at near-minimal height). By contrast, $calE_B^((120))(X)$ smoothly trades off $ell^1$ budget from $B approx 6.000$ ($X lt.eq 24$, improving on $2times$ Chebyshev's $B = 10$ in both budget and excess) up to $B approx 15.029$ at $X = 32768$, with outward-rounded Arb duality gaps uniformly at most $8.57 times 10^(-9)$. Crucially, Corollary 1.1 proves that this bounded-height ($K approx 2$) regime *cannot* persist along any sequence driving $epsilon arrow.r 0$: at the first nontrivial zero $rho_1 = 1/2 + 14.1347251417dots i$ (ball-enclosed in 80-digit Arb arithmetic along with $rho_2, dots, rho_50$), we obtain
$ |calM g(rho_1)| = 0.039832339023dots, quad 1/4 |calM g(rho_1)|^2 = 3.96653808018dots times 10^(-4) gt.eq 3.9665 times 10^(-4). $
On the tightest $L = 120$ reconstructed LP certificate ($X = 1536$, $epsilon K approx 0.162950$), the squared spectral ratio $R_(rho_k)(c) := (4 epsilon(c) K(c)) / (|calM g(rho_k)|^2)$ attains its minimum across the first 50 zeros $rho_1, dots, rho_50$ at $rho_1$ with $min_(1 lt.eq k lt.eq 50) R_(rho_k)(c) > 410.8108$ (approximately $410.8109$, amplitude ratio $sqrt(R_(rho_1)) approx 20.2685$, while individual squared ratios across $rho_1, dots, rho_50$ extend up to $approx 4.86 times 10^8$; @fig:e3e4, panel b), confirming unconditional agreement with Theorem 1 while quantifying the gap remaining between finite-grid optimization and the single-zero spectral floor.

== E4: Planted Controls

@fig:e3e4 (panel a) performs high-precision arithmetic cross-checks of Theorem 5's explicit telescoping sequence $F_(b,n)$ across six odd orders $n in {1, 3, 5, 7, 9, 11}$ at the balanced scale $hat(X)_n := K_(b,n) / epsilon_(b,n) = (2 / (log 2)) 16^n$ (spanning twelve decades from $hat(X)_1 approx 46.2$ to $hat(X)_(11) approx 5.08 times 10^(13)$), evaluating $J_n := epsilon_(b,n) + K_(b,n) / hat(X)_n = 2 epsilon_(b,n)$ (whose exact power-law scaling and constant ratios hold identically by Theorem 5(2)--(3)):
- For $b = 4$ ($beta = 1/2$), the Arb Mellin zero residual is $< 1.94 times 10^(-80)$, the log--log slope of $J_n$ vs. $hat(X)_n$ evaluates to *$-0.500000$* (matching $-1/2$), and both the product ratio $(epsilon^(beta) K^(1-beta)) / (beta |calM g(rho_4)|)$ and the plotted cost ratio $J_n / (C_4 hat(X)_n^(-1/2))$ equal *$2.5541$* across all 12 decades (at the theorem scale $X_n = 16^n$, the cost ratio is $2.9211$).
- For $b = 8$ ($beta = 3/4$), the Arb Mellin zero residual is $< 2.74 times 10^(-80)$, the log--log slope evaluates to *$-0.250000$* (matching $-1/4$), the product ratio $(epsilon^(beta) K^(1-beta)) / (beta |calM g(rho_8)|)$ equals *$1.5497$*, and the plotted cost ratio $J_n / (C_8 hat(X)_n^(-1/4))$ equals *$1.7662$* across all 12 decades (at the theorem scale $X_n = 16^n$, the cost ratio is $2.6327$).
- Finally, testing the 16-variable balanced $N_8 (m t / 16)$ floor subspace ($1 lt.eq m lt.eq 16$, period $256$) in HiGHS returned `Infeasible` across all nine objective scales $X in {8, 16, dots, 2048}$ (confirming solver stability on a feasible region independent of $X$), while `Z3 QF_LRA` verified exact unsatisfiability (`UNSAT`) directly, consistent with both Proposition 6(2) ($sigma_0 = 3/4$, $calM g(3/4) approx 0.818175 > 0$) and the exact two-point algebraic contradiction $f(32) = -8 S(2) lt.eq -16 < 0$ proved in Section 5.

#figure(
  image("figures/fig3_spectral_ratios_and_planted_control.pdf", width: 100%),
  caption: [*(a)* Planted zero controls (Theorem 5; critical-line $b = 4$ vs. off-line $b = 8$): constructed cost $J_n = epsilon_n + K_n / hat(X)_n$ at balanced scale $hat(X)_n = K_n / epsilon_n$, confirming the exact log--log slope shift from $-0.500000$ ($b=4, beta=1/2$) to $-0.250000$ ($b=8, beta=3/4$) across twelve decades and tracking Theorem 1's lower curve within constant cost ratios $2.554$ ($b=4$) and $1.766$ ($b=8$; product ratios $2.554$ and $1.550$). *(b)* Ball-enclosed spectral ratios $R_(rho_k)(c^*)$ across the first 50 Riemann zeros $rho_1, dots, rho_50$ on the tightest $L=120$ LP certificate ($X = 1536$), all strictly exceeding the barrier $R_rho = 1$ with minimum $approx 410.81$ at $rho_1$.],
) <fig:e3e4>

== Dual-Oracle Summary

To eliminate single-implementation bias, Oracle A's outputs (`python-flint` 80-digit Arb + `HiGHS 1.16.0` + exact incremental breakpoint sweeps) were audited by an independently written Oracle B built on a disjoint mathematical software stack (`PARI/GP` + `mpmath` at 80 decimal digits + `Z3 QF_LRA`) whose sole inputs were the mathematical specification and Oracle A's JSON artifact (without reading Oracle A's source code). @tab:oracleb summarizes the six specified verification categories: all six passed with *zero recorded discrepancies* (`disagreements_count = 0`). In particular, Oracle B verified all 26 archived rational certificates (including both $X = 1536$ certificates; Variant B horizons $T gt.eq 96$ are abbreviated in the JSON and rest on Oracle A's evaluation together with Theorem 2B) across 592,161 exact rational breakpoints plus 400 extra tail probes, checked independent `Z3 QF_LRA` truncated-integral dual witnesses across all 12 archived $L = 120$ LP problems and the $2times$ Chebyshev anchor, and proved 16-variable $N_8$ floor-subspace infeasibility (`UNSAT`) directly in `Z3 QF_LRA`.

#figure(
  table(
    columns: 4,
    align: (left, left, left, left),
    stroke: none,
    table.hline(stroke: 1.0pt),
    table.header(
      [Audit Category], [Independent Stack], [Scope Audited], [Agreement / Result],
    ),
    table.hline(stroke: 0.6pt),
    [1. Möbius variation $V(T)$], [`PARI/GP` exact], [14 horizons $T in [4, 512]$], [14/14 exact rational match],
    [2. Saved certificates], [`Fraction` + `mpmath` 80 dps], [26 saved certs (592,161 exact pts + 400 B32/B64 probes, incl. $X=1536$)], [26/26 inside Arb; max err $lt.eq 4.26 times 10^(-60)$],
    [3. SMT majorization & duals], [`Z3 QF_LRA`], [5 certs (462 intervals) + 13 truncated-integral LP relaxations ($L in {30, 120}$)], [All `UNSAT`; independent weaker lower bounds confirmed],
    [4. Riemann zeros $rho_1, dots, rho_50$], [`mpmath` 80 dps (50) + `PARI/GP` (first 10)], [50 zeros + ratios on $X=1536$ (B amplitude $sqrt(R_(rho_1)) approx 20.2685$, A squared $R_(rho_1) approx 410.8109$)], [$|Delta gamma| lt.eq 4.78 times 10^(-58)$; $|Delta calM g| lt.eq 1.80 times 10^(-62)$],
    [5. Corollary 4 valuations], [`PARI/GP` `valuation`], [9 $(T, n)$ pairs, $n lt.eq 1000$], [Exact $D, min v_p$; float err $lt.eq 1.17 times 10^(-15)$],
    [6. E4 planted & $N_8$ controls], [`mpmath` 80 dps + `Z3 QF_LRA`], [$b in {4, 8}$, $n lt.eq 11$, $calM g(3/4)$, 16-var $N_8$ infeasibility], [Exact slopes $-1/2, -1/4$; 16-var `UNSAT`; 0 discrepancies],
    table.hline(stroke: 1.0pt),
  ),
  caption: [Independent dual-oracle cross-verification across six specified audit categories (`PARI/GP + mpmath + Z3` auditing `FLINT/Arb + HiGHS`). All six categories passed with zero recorded discrepancies.],
) <tab:oracleb>

// =========================================================================
= Conclusion
// =========================================================================

We have isolated and proved a sharp variational bridge between Chebyshev's elementary divisibility method, integral factorial ratios, and the zero distribution of $zeta(s)$. The exact linear height identity $K(c) = -sum_i c_i$ collapses supremum-norm control into linear programming, the Mellin--bathtub argument yields an unconditional zero-by-zero spectral barrier $epsilon(c)^beta K(c)^(1-beta) gt.eq beta |calM g(rho)|$, and two constructive Möbius-convolution families (single-period signed rounding and its two-scale binary carry-cover refinement) match the spectral scaling exponent $Theta - 1$ unconditionally.

== Open Directions

Three concrete directions remain open:
1. *Multi-zero spectral lower bounds.* While a single zero $rho_1$ forces $epsilon K gt.eq 3.9665 times 10^(-4)$, the $L = 120$ LP achieves $epsilon K approx 0.16295$ ($approx 410.8times$ higher). Combining finitely many zeros $rho_1, dots, rho_N$ via a positive-definite quadratic or dual-measure formulation (in the spirit of Burnol @burnol2002lower) should tighten the constant substantially.
2. *True asymptotic constant for Variant A.* Empirically $(T epsilon(c_T^((A)))) / V(T)$ spans approximately $0.7978$--$1.5737$ through $T = 512$ (approximately $1.499$--$1.574$ for $T gt.eq 128$) instead of growing like $log T$. Determining whether $(T epsilon(c_T^((A)))) / V(T)$ remains $O(1)$ (or $o(log T)$) because most variation mass of $G$ concentrates away from $u approx 1$ is a sharp analytic question.
3. *Extension to Dedekind zeta functions and $L$-functions.* Replacing floor dilates by ideal-norm counting functions and tracking real Siegel zeros via Proposition 6 offers a direct, elementary testbed for comparing local prime-power divisibility across number fields.

== Disclosures

This manuscript is preprint v#VERSION and has not undergone formal academic peer review. Version #VERSION upgrades headings, prose formatting, and pure sans-serif vector figures while leaving all v1.0.2 theorems, proofs, Lean 4 library, FormalGen artifacts (whose archived `source_sha256` receipt field `f206dcb1...` remains bound to the serialized source bundle of locked `v1.0.2` manuscript `c4aefe8c...`), and Oracle A/B computational results unchanged. Frontier AI models assisted with proof exploration, Lean 4 and Python implementation, manuscript drafting, and internal multi-model adversarial review; independent deterministic checkers (Lean 4 `leanchecker`, upstream FormalGen, FLINT/Arb, PARI/GP, mpmath, and Z3) decided all formal and computational verification outcomes. The author takes sole responsibility for all mathematical statements, proofs, and any remaining errors. This research is conducted independently and is archived under the Apache-2.0 license at `github.com/hamiltoneyeinc/verified-research` (tag #raw("spectral-cost-adelic-divisibility-v" + VERSION)) and Zenodo (v#VERSION DOI #link("https://doi.org/" + ZENODO_DOI)[#raw(ZENODO_DOI)], historical v1.0.2 DOI #raw(V1_0_2_DOI), evergreen concept DOI #raw(CONCEPT_DOI)).

#[
  #set text(size: 8.8pt)
  #bibliography("refs.bib", style: "plos")
]
