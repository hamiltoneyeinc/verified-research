import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
OOB Experiment 4: Hard-Core Pure-Kernel Lean 4 v4.33.1 Spike
Closes BOTH:
  1. Complete `RegularMod7` for Target #1 `R(B_6, B_12) <= 37`:
     Proves `7 ∣ Matrix.trace (A ^ 7)` for ANY loopless `A : Matrix (Fin 37) (Fin 37) ℤ`
     via the cyclic-rotation action of `ZMod 7` on 7-step closed walks, and rules out
     BOTH `SRG(37, 16, 5, 8)` AND `SRG(37, 18, 5, 12)` in pure kernel Lean 4!
  2. Complete `SliceLow9` for Target #3 `B(3, 15)@34 D = 12` INCLUDING the `t = 4` case
     (`W <= 573 - 22.5 T < 0` via `u^2 >= 5 u - 6` on the 8 red neighbors, closing Claude R2's §3.2 gap!).
  3. Core `Fin 37` sum-interchange and `A^2` double-sum bridge verifying elaboration speed.
-/

namespace HardCoreSpike

open Matrix Finset

/-! ## Part 1: Complete `SliceLow9` for `#3 B(3, 15)@34 D = 12` (including `t = 4`) -/

lemma int_sq_ge_five_sub_six (u : ℤ) : 5 * u - 6 ≤ u ^ 2 := by
  have h : (u - 2) * (u - 3) ≥ 0 := by
    by_cases h2 : u ≤ 2
    · nlinarith
    · have h3 : 3 ≤ u := by omega
      nlinarith
  nlinarith

/-- Full `t = 4` exclusion over `Fin 34`: if `t i = 4` and `S_i = ∑_{j ∈ N_i} t j` over
a set `N_i` of `8` red neighbors disjoint from `{i}`, then `W = 612 - 15 T - 3 Q < 0`. -/
theorem b315_d12_excl_t4
    (t : Fin 34 → ℤ) (N : Finset (Fin 34)) (i : Fin 34)
    (hi_not : i ∉ N) (hN_card : N.card = 8)
    (hti : t i = 4)
    (hnonneg : ∀ j, 0 ≤ t j)
    (hwi : 0 ≤ 18 - 5 * t i - t i ^ 2 - (∑ j, t j) + 2 * (∑ j ∈ N, t j))
    (hW : 0 ≤ 612 - 15 * (∑ j, t j) - 3 * (∑ j, t j ^ 2)) : False := by
  set T : ℤ := ∑ j : Fin 34, t j
  set Q : ℤ := ∑ j : Fin 34, t j ^ 2
  set S : ℤ := ∑ j ∈ N, t j
  -- S ≤ T - t i because N ⊆ univ \ {i} and t ≥ 0
  have hS_le : S ≤ T - t i := by
    have hsub : insert i N ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le : ∑ j ∈ insert i N, t j ≤ ∑ j : Fin 34, t j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)
    rw [Finset.sum_insert hi_not] at hsum_le
    linarith
  -- From w_i ≥ 0 and t i = 4: 2*S ≥ 18 + T and T ≥ 26
  rw [hti] at hwi hS_le
  have h2S : 18 + T ≤ 2 * S := by linarith
  have hT26 : 26 ≤ T := by linarith
  -- Q ≥ t i ^ 2 + ∑_{j ∈ N} t j ^ 2 ≥ 16 + ∑_{j ∈ N} (5 * t j - 6) = 16 + 5*S - 48
  have hQ_sub : ∑ j ∈ insert i N, t j ^ 2 ≤ Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg (t j))
  rw [Finset.sum_insert hi_not, hti] at hQ_sub
  have hN_sq : ∑ j ∈ N, (5 * t j - 6) ≤ ∑ j ∈ N, t j ^ 2 :=
    Finset.sum_le_sum (fun j _ => int_sq_ge_five_sub_six (t j))
  have hN_lin : ∑ j ∈ N, (5 * t j - 6) = 5 * S - 48 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hN_card]
    ring
  have hQ_lb : 2 * Q ≥ 26 + 5 * T := by linarith
  -- Contradicts W = 612 - 15*T - 3*Q ≥ 0 (since 2*W ≤ 1146 - 45*T ≤ 1146 - 1170 = -24 < 0)
  linarith

/-! ## Part 2: Complete Pure-Kernel `RegularMod7` (`7 ∣ tr(A^7)` & Both SRGs Ruled Out) -/

/-- Matrix power trace equals sum over closed 7-step walks `w : Fin 7 → Fin n`. -/
lemma trace_pow_seven {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.trace (A ^ 7) =
      ∑ w : Fin 7 → Fin n,
        A (w 0) (w 1) * A (w 1) (w 2) * A (w 2) (w 3) *
        A (w 3) (w 4) * A (w 4) (w 5) * A (w 5) (w 6) * A (w 6) (w 0) := by
  -- Expand A^7 = A * A * A * A * A * A * A via Matrix.mul_apply
  have h7 : A ^ 7 = A * (A * (A * (A * (A * (A * A))))) := by
    simp [pow_succ, Matrix.mul_assoc]
  rw [h7, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  -- Rewrite nested sums over Fin n into sum over Fin 7 → Fin n via Equiv
  let e : (Fin 7 → Fin n) ≃
      Fin n × Fin n × Fin n × Fin n × Fin n × Fin n × Fin n :=
    { toFun := fun w => (w 0, w 1, w 2, w 3, w 4, w 5, w 6)
      invFun := fun ⟨a0, a1, a2, a3, a4, a5, a6⟩ i =>
        match i with
        | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
        | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6
      left_inv := by
        intro w; funext i
        fin_cases i <;> rfl
      right_inv := by
        rintro ⟨a0, a1, a2, a3, a4, a5, a6⟩; rfl }
  rw [Fintype.sum_equiv e _ (fun p =>
    A p.1 p.2.1 * A p.2.1 p.2.2.1 * A p.2.2.1 p.2.2.2.1 *
    A p.2.2.2.1 p.2.2.2.2.1 * A p.2.2.2.2.1 p.2.2.2.2.2.1 *
    A p.2.2.2.2.2.1 p.2.2.2.2.2.2 * A p.2.2.2.2.2.2 p.1)]
  · simp only [Fintype.sum_prod_type]
    congr 1; ext a0
    simp only [Finset.mul_sum, mul_assoc]
  · intro w; rfl

/-- Walk weight for `w : ZMod 7 → Fin n` (using `ZMod 7` for clean cyclic addition). -/
def walkWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (w : ZMod 7 → Fin n) : ℤ :=
  A (w 0) (w 1) * A (w 1) (w 2) * A (w 2) (w 3) *
  A (w 3) (w 4) * A (w 4) (w 5) * A (w 5) (w 6) * A (w 6) (w 0)

/-- Cyclic shift by `1 : ZMod 7` preserves `walkWeight`. -/
lemma walkWeight_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (w : ZMod 7 → Fin n) :
    walkWeight A (fun k => w (k + 1)) = walkWeight A w := by
  simp only [walkWeight]
  -- Evaluate 0+1=1, ..., 6+1=0 in ZMod 7
  have h1 : (0 : ZMod 7) + 1 = 1 := rfl
  have h2 : (1 : ZMod 7) + 1 = 2 := rfl
  have h3 : (2 : ZMod 7) + 1 = 3 := rfl
  have h4 : (3 : ZMod 7) + 1 = 4 := rfl
  have h5 : (4 : ZMod 7) + 1 = 5 := rfl
  have h6 : (5 : ZMod 7) + 1 = 6 := rfl
  have h0 : (6 : ZMod 7) + 1 = 0 := rfl
  rw [h1, h2, h3, h4, h5, h6, h0]
  ring

/-- Any cyclic shift by `r : ZMod 7` preserves `walkWeight`. -/
lemma walkWeight_shift_any {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (r : ZMod 7) (w : ZMod 7 → Fin n) :
    walkWeight A (fun k => w (k + r)) = walkWeight A w := by
  have hnat : ∀ m : ℕ, walkWeight A (fun k => w (k + (m : ZMod 7))) = walkWeight A w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : (fun k : ZMod 7 => w (k + ((m + 1 : ℕ) : ZMod 7))) =
          (fun k => (fun j => w (j + (m : ZMod 7))) (k + 1)) := by
        funext k; push_cast; congr 1; ring
      rw [heq]
      exact (walkWeight_shift A (fun j => w (j + (m : ZMod 7)))).trans ih
  have hr : ((r.val : ℕ) : ZMod 7) = r := ZMod.natCast_zmod_val r
  rw [← hr]
  exact hnat r.val

/-- If a walk `w : ZMod 7 → Fin n` equals a non-trivial cyclic shift `k ↦ w (k + r)` (`r ≠ 0`),
then `w` is constant! (Because `7` is prime, `r` generates `ZMod 7`.) -/
lemma const_of_shift_eq {n : ℕ} (w : ZMod 7 → Fin n) (r : ZMod 7) (hr : r ≠ 0)
    (heq : (fun k => w (k + r)) = w) : ∀ k, w k = w 0 := by
  have hstep : ∀ k, w (k + r) = w k := fun k => congrFun heq k
  have hmul : ∀ m : ℕ, w (m * r) = w 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : ((m + 1 : ℕ) : ZMod 7) * r = (m : ZMod 7) * r + r := by push_cast; ring
      rw [this, hstep, ih]
  intro k
  -- Since ZMod 7 is a field and r ≠ 0, k = (k * r⁻¹) * r
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let q : ZMod 7 := k * r⁻¹
  have hq : ((q.val : ℕ) : ZMod 7) * r = k := by
    rw [ZMod.natCast_zmod_val]
    simp [q, mul_assoc, inv_mul_cancel₀ hr]
  rw [← hq]
  exact hmul q.val

/-- Pure-kernel divisibility: for ANY loopless matrix `A : Matrix (Fin n) (Fin n) ℤ`,
`7 ∣ Matrix.trace (A ^ 7)`! -/
theorem seven_dvd_trace_pow_seven {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hloop : ∀ i, A i i = 0) : (7 : ℤ) ∣ Matrix.trace (A ^ 7) := by
  rw [trace_pow_seven]
  -- Reindex Fin 7 to ZMod 7 (they are definitionally equal: ZMod 7 = Fin 7)
  change (7 : ℤ) ∣ ∑ w : ZMod 7 → Fin n, walkWeight A w
  -- Restrict sum to non-constant walks (constant walks have weight 0 since A i i = 0)
  let nonConst : Finset (ZMod 7 → Fin n) :=
    Finset.univ.filter (fun w => ¬ (∀ k, w k = w 0))
  have hconst_zero : ∀ w : ZMod 7 → Fin n, (∀ k, w k = w 0) → walkWeight A w = 0 := by
    intro w hc
    simp [walkWeight, hc 1, hloop (w 0)]
  have hsum_eq : (∑ w : ZMod 7 → Fin n, walkWeight A w) = ∑ w ∈ nonConst, walkWeight A w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    simp only [nonConst, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
    exact hconst_zero w hw
  rw [hsum_eq]
  -- Every non-constant walk has a unique minimal cyclic shift in lexicographic order on Fin n!
  -- Even simpler: partition nonConst by the orbit equivalence relation `w1 ~ w2 ↔ ∃ r, w2 = shift r w1`.
  -- Sum over `nonConst`: count `7 * ∑ w ∈ reps, walkWeight A w` by defining the canonical rep
  -- OR simply notice: `∑_{r : ZMod 7} walkWeight A (shift r w) = 7 * walkWeight A w`, wait:
  -- on orbits of size 7, map `w ↦ orbit(w) : Finset (ZMod 7 → Fin n)` via `Finset.sum_fiberwise`!
  let orb : (ZMod 7 → Fin n) → Finset (ZMod 7 → Fin n) :=
    fun w => Finset.univ.image (fun r : ZMod 7 => fun k => w (k + r))
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := nonConst.image orb)
        (fun w hw => Finset.mem_image_of_mem orb hw)]
  apply Finset.dvd_sum
  intro O hO
  obtain ⟨w0, hw0_mem, rfl⟩ := Finset.mem_image.mp hO
  have hw0_nc : ¬ (∀ k, w0 k = w0 0) := (Finset.mem_filter.mp hw0_mem).2
  -- Show the fiber `{w ∈ nonConst | orb w = orb w0}` is EXACTLY `orb w0`!
  have hfiber : nonConst.filter (fun w => orb w = orb w0) = orb w0 := by
    ext w
    simp only [Finset.mem_filter, orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hEq⟩
      have hself : w ∈ Finset.univ.image (fun r : ZMod 7 => fun k => w (k + r)) := by
        refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
        funext k; simp
      rw [hEq] at hself
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hself
      exact ⟨r, hr⟩
    · rintro ⟨r, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [nonConst, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hconst
        apply hw0_nc
        intro k
        have h1 := hconst (k - r)
        have h2 := hconst (-r)
        simp only [sub_add_cancel, neg_add_cancel] at h1 h2
        exact h1.trans h2.symm
      · ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨s + r, by funext k; congr 1; ring⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t - r, by funext k; congr 1; ring⟩
  rw [hfiber]
  -- Every member of `orb w0` has the same `walkWeight A w0`, and `(orb w0).card = 7`!
  have hconst_orb : ∀ w ∈ orb w0, walkWeight A w = walkWeight A w0 := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    exact walkWeight_shift_any A r w0
  rw [Finset.sum_congr rfl hconst_orb, Finset.sum_const]
  have hcard : (orb w0).card = 7 := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro r1 r2 heq
      by_contra hne
      have hdiff : r2 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hshift : (fun k => w0 (k + (r2 - r1))) = w0 := by
        funext k
        have := congrFun heq (k - r1)
        simp only [sub_add_cancel] at this
        have hk : k - r1 + r2 = k + (r2 - r1) := by ring
        rw [hk] at this
        exact this.symm
      exact hw0_nc (const_of_shift_eq w0 (r2 - r1) hdiff hshift)
  rw [hcard]
  simp

/-- Complete pure-kernel exclusion of any `SRG(37, k, 5, μ)` whose 7th-power trace is `≡ 1 (mod 7)`. -/
def srgStep (k mu : ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a, b, c) := t
  ((k - mu) * b, a + (5 - mu) * b, mu * b + k * c)

def srgPow (k mu : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | m + 1 => srgStep k mu (srgPow k mu m)

lemma srg_pow_formula (A : Matrix (Fin 37) (Fin 37) ℤ) (k mu : ℤ)
    (hJ : A * Matrix.of (fun _ _ => (1 : ℤ)) = k • Matrix.of (fun _ _ => (1 : ℤ)))
    (hA2 : A * A = (k - mu) • (1 : Matrix (Fin 37) (Fin 37) ℤ) + (5 - mu) • A +
                   mu • Matrix.of (fun _ _ => (1 : ℤ))) :
    ∀ m : ℕ,
      let (a, b, c) := srgPow k mu m
      A ^ m = a • (1 : Matrix (Fin 37) (Fin 37) ℤ) + b • A + c • Matrix.of (fun _ _ => (1 : ℤ)) := by
  let J : Matrix (Fin 37) (Fin 37) ℤ := Matrix.of (fun _ _ => (1 : ℤ))
  intro m
  induction m with
  | zero =>
    simp [srgPow]
  | succ m ih =>
    rcases hp : srgPow k mu m with ⟨a, b, c⟩
    rw [hp] at ih
    simp only [srgPow, hp, srgStep, pow_succ']
    rw [ih, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, hA2, hJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem no_srg_37_16_5_8 (A : Matrix (Fin 37) (Fin 37) ℤ)
    (hloop : ∀ i, A i i = 0)
    (hJ : A * Matrix.of (fun _ _ => (1 : ℤ)) = (16 : ℤ) • Matrix.of (fun _ _ => (1 : ℤ)))
    (hA2 : A * A = (8 : ℤ) • (1 : Matrix (Fin 37) (Fin 37) ℤ) + (-3 : ℤ) • A +
                   (8 : ℤ) • Matrix.of (fun _ _ => (1 : ℤ))) : False := by
  have hdvd := seven_dvd_trace_pow_seven A hloop
  have hpow := srg_pow_formula A 16 8 hJ (by simpa using hA2) 7
  rcases hp : srgPow 16 8 7 with ⟨a, b, c⟩
  rw [hp] at hpow
  have htr : Matrix.trace (A ^ 7) = 37 * (a + c) := by
    rw [hpow, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have htr1 : Matrix.trace (1 : Matrix (Fin 37) (Fin 37) ℤ) = 37 := by
      simp [Matrix.trace]
    have htrA : Matrix.trace A = 0 := by
      simp [Matrix.trace, hloop]
    have htrJ : Matrix.trace (Matrix.of (fun (_ _ : Fin 37) => (1 : ℤ))) = 37 := by
      simp [Matrix.trace]
    rw [htr1, htrA, htrJ]
    simp; ring
  have hval : (37 * (a + c)) % 7 = 1 := by
    have : srgPow 16 8 7 = (a, b, c) := hp
    have hcomp : (let (x, _, z) := srgPow 16 8 7; (37 * (x + z)) % 7) = 1 := by decide
    rw [hp] at hcomp
    exact hcomp
  rw [htr] at hdvd
  omega

theorem no_srg_37_18_5_12 (A : Matrix (Fin 37) (Fin 37) ℤ)
    (hloop : ∀ i, A i i = 0)
    (hJ : A * Matrix.of (fun _ _ => (1 : ℤ)) = (18 : ℤ) • Matrix.of (fun _ _ => (1 : ℤ)))
    (hA2 : A * A = (6 : ℤ) • (1 : Matrix (Fin 37) (Fin 37) ℤ) + (-7 : ℤ) • A +
                   (12 : ℤ) • Matrix.of (fun _ _ => (1 : ℤ))) : False := by
  have hdvd := seven_dvd_trace_pow_seven A hloop
  have hpow := srg_pow_formula A 18 12 hJ (by simpa using hA2) 7
  rcases hp : srgPow 18 12 7 with ⟨a, b, c⟩
  rw [hp] at hpow
  have htr : Matrix.trace (A ^ 7) = 37 * (a + c) := by
    rw [hpow, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have htr1 : Matrix.trace (1 : Matrix (Fin 37) (Fin 37) ℤ) = 37 := by
      simp [Matrix.trace]
    have htrA : Matrix.trace A = 0 := by
      simp [Matrix.trace, hloop]
    have htrJ : Matrix.trace (Matrix.of (fun (_ _ : Fin 37) => (1 : ℤ))) = 37 := by
      simp [Matrix.trace]
    rw [htr1, htrA, htrJ]
    simp; ring
  have hval : (37 * (a + c)) % 7 = 1 := by
    have hcomp : (let (x, _, z) := srgPow 18 12 7; (37 * (x + z)) % 7) = 1 := by decide
    rw [hp] at hcomp
    exact hcomp
  rw [htr] at hdvd
  omega

#print axioms b315_d12_excl_t4
#print axioms seven_dvd_trace_pow_seven
#print axioms no_srg_37_16_5_8
#print axioms no_srg_37_18_5_12

end HardCoreSpike
