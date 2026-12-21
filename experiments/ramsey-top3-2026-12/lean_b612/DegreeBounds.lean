import Parity

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


lemma x1 (i : V) : G.x i ≤ 1 := by unfold x; have := G.max_deg_le_18 i; omega

lemma cost (i : V) : 0 ≤ 3 * G.x i ^ 2 + G.w i - 2 := by
  by_cases h : G.x i = 0
  · have := G.oddFloor i (by rw [h]; decide)
    rw [h]; omega
  have := G.w0 i
  rcases show G.x i ≤ -1 ∨ G.x i ≥ 1 by omega with h|h <;> nlinarith

lemma budget : ∑ i, (3 * G.x i ^ 2 + G.w i - 2) = 37 := by
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change 3 * G.Q + G.W - 37 * 2 = 37
  rw [G.compass_global]; ring

lemma cost_le (i : V) : 3 * G.x i ^ 2 + G.w i - 2 ≤ 37 :=
  (single_le_sum (f := fun j => 3 * G.x j ^ 2 + G.w j - 2)
    (fun j _ => G.cost j) (mem_univ i)).trans G.budget.le

lemma xm3 (i : V) : -3 ≤ G.x i := by
  have := G.w0 i
  have := G.cost_le i
  by_contra! h
  nlinarith [show G.x i ≤ -4 by omega]

lemma at18 (i : V) (hi : G.x i = 1) : ∀ j, G.x j = 1 := by
  have hd : G.deg i = 18 := by unfold x at hi; omega
  have hr : G.R i ≤ G.w i := sum_le_sum fun j _ =>
    mul_le_of_le_one_right (G.E_nonneg i j) (G.x1 j)
  have hu : G.U i - G.S i ≤ G.Q - G.T := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · simp only [a, zero_mul, sub_zero]
      by_cases h : G.x j ≤ 0
      · nlinarith [sq_nonneg (G.x j)]
      · nlinarith [show G.x j ≥ 1 by omega]
    · simp [a]
  have hw := G.two_Aw_identity i
  have hc := G.compass_row i
  rw [hi] at hw hc
  let f := fun j => G.A i j * G.w j + G.A i j * G.x j ^ 2 + G.A i j * G.x j
  have hf : ∑ j, f j ≤ 36 - 4 * G.w i := by
    simp only [f, sum_add_distrib]
    unfold U S at *
    linarith
  have low (j : V) : 0 ≤ f j := by
    have := G.w0 j
    have := G.x1 j
    have := G.xm3 j
    unfold f
    rcases G.zero_one i j with a|a <;> rw [a]
    · simp
    interval_cases G.x j <;> linarith
  have wi : G.w i ≤ 8 := by
    have := sum_nonneg (s := univ) (fun j _ => low j)
    have := G.w_even i
    omega
  have edge (j : V) (a : G.A i j = 1) :
      2 ≤ f j ∧ (f j = 2 → G.w i = 0 → G.x j = 1) := by
    have b := G.red_bound i j a
    rw [hi] at b
    have c := G.compass_row j
    have := G.E_nonneg i j
    have := G.w0 j
    have := G.x1 j
    have := G.xm3 j
    have p : G.x j = -2 ∨ G.x j = 0 → 2 ≤ G.w j :=
      fun hp => G.oddFloor j (by omega)
    simp only [f, a, one_mul]
    interval_cases G.x j <;> norm_num at b c p ⊢ <;> omega
  have lower (j : V) : 2 * G.A i j ≤ f j := by
    rcases G.zero_one i j with a|a
    · rw [a, mul_zero]; exact low j
    · rw [a, mul_one]; exact (edge j a).1
  have total : ∑ j, 2 * G.A i j = 36 := by rw [← mul_sum]; change 2 * G.deg i = _; omega
  have hw0 := G.w0 i
  have eq := tight lower (by omega)
  have wi0 : G.w i = 0 := by
    have := sum_le_sum (s := univ) (fun j _ => lower j)
    omega
  have si : G.S i = G.deg i := by
    apply sum_congr rfl
    intro j _
    rcases G.zero_one i j with a|a
    · simp [a]
    · rw [(edge j a).2 (by rw [← eq, a, mul_one]) wi0, mul_one]
  have ht : ∑ _ : V, (1 : ℤ) ≤ G.T := by norm_num; linarith
  exact tight G.x1 ht

lemma pair_bound {f : V → ℤ} (h : ∀ i, 0 ≤ f i) {i j : V} (ne : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact add_le_add_right (single_le_sum (f := f) (fun k _ => h k)
    (mem_erase.mpr ⟨ne.symm, mem_univ j⟩)) _

lemma qcost (i : V) : 0 ≤ G.x i ^ 2 + G.x i := by
  have := G.x1 i
  have := G.xm3 i
  interval_cases G.x i <;> decide

lemma qt (i : V) : G.x i ^ 2 + G.x i ≤ G.Q + G.T := by
  unfold Q T
  rw [← sum_add_distrib]
  exact single_le_sum (f := fun j => G.x j ^ 2 + G.x j) (fun k _ => G.qcost k) (mem_univ i)

lemma Rlo (i : V) (b : ℤ) (hb : ∀ j, i ≠ j → b ≤ G.x j) : b * G.w i ≤ G.R i := by
  unfold w R
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j; simp [G.ed]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb j e) (G.E_nonneg i j)

/-- Keep the quadratic slack of the nonadjacent vertices in the deficit sum. -/
lemma low_bound (mx : ∀ j, G.x j ≤ 0) (i : V)
    (others : ∀ j, i ≠ j → -2 ≤ G.x j) :
    (G.x i = -3 → 64 + 4 * (G.Q + G.T) + 4 * G.w i + 4 * G.R i ≤ 0) ∧
    (G.x i = -2 → 28 + 4 * (G.Q + G.T) + 2 * G.w i + 4 * G.R i ≤ 0) := by
  have pt (j : V) : G.A i j * G.w j ≤
      G.w j - 2 - 3 * G.x j - G.x j ^ 2 + 2 * G.A i j + 3 * (G.A i j * G.x j) +
      G.A i j * G.x j ^ 2 + (if i = j then 2 + 3 * G.x i + G.x i ^ 2 - G.w i else 0) := by
    by_cases h : i = j
    · subst j; rw [if_pos rfl, G.loopless]; exact le_of_eq (by ring)
    rw [if_neg h]
    rcases G.zero_one i j with a|a
    · have := mx j
      have := others j h
      have := G.w0 j
      have p := G.oddFloor j
      rw [a]
      interval_cases G.x j <;> norm_num at p ⊢ <;> omega
    · rw [a]; exact le_of_eq (by ring)
  have hl := sum_le_sum (s := univ) (fun j _ => pt j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sum_ite_eq, mem_univ, if_true] at hl
  change _ ≤ G.W - 37 * 2 - 3 * G.T - G.Q + 2 * G.deg i + 3 * G.S i + G.U i +
    (2 + 3 * G.x i + G.x i ^ 2 - G.w i) at hl
  have hc := G.compass_row i
  have hw := G.two_Aw_identity i
  rw [G.compass_global, show G.deg i = 17 + G.x i by simp [x]] at hl
  constructor <;> intro hx <;> rw [hx] at hl hc hw <;> linarith

lemma xm2 (mx : ∀ j, G.x j ≤ 0) (i : V) : -2 ≤ G.x i := by
  by_contra! h
  have hi : G.x i = -3 := by have := G.xm3 i; omega
  have ho (j : V) (ne : i ≠ j) : -2 ≤ G.x j := by
    have hc := pair_bound G.cost ne
    rw [G.budget, hi] at hc
    have := G.w0 i
    have := G.w0 j
    by_contra! h'
    nlinarith [show G.x j ≤ -3 by omega]
  have hc := G.cost_le i
  have ht := G.qt i
  rw [hi] at hc ht
  linarith [(G.low_bound mx i ho).1 hi, G.Rlo i (-2) ho]

lemma xm1 (mx : ∀ j, G.x j ≤ 0) (i : V) : -1 ≤ G.x i := by
  by_contra! h
  have hi : G.x i = -2 := by have := G.xm2 mx i; omega
  have up : G.w i ≤ 1 - G.T := by
    have hS : G.T - G.x i ≤ G.S i := by
      have hpt (j : V) : G.x j - (if i = j then G.x i else 0) ≤ G.A i j * G.x j := by
        by_cases he : i = j
        · subst j; simp [G.loopless]
        rcases G.zero_one i j with a|a <;> simp [he, a, mx j]
      simpa [sum_sub_distrib, T, S] using sum_le_sum (s := univ) (fun j _ => hpt j)
    have hc := G.compass_row i
    rw [hi] at hc hS
    linarith
  have lb (j : V) (hj : G.x j = -2) :=
    (G.low_bound mx j fun k _ => G.xm2 mx k).2 hj
  by_cases big : 4 ≤ G.Q + G.T
  · have floor8 (j : V) (hj : G.x j = -2) : 8 ≤ G.w j := by
      have := lb j hj
      have := G.Rlo j (-2) (fun k _ => G.xm2 mx k)
      omega
    have pt (j : V) : 8 * (G.x j ^ 2 + G.x j) - G.x j ≤ 3 * G.x j ^ 2 + G.w j - 2 := by
      have := G.xm2 mx j
      have := mx j
      have := G.w0 j
      have := G.cost j
      have p := floor8 j
      interval_cases G.x j <;> norm_num at * <;> omega
    have hs := sum_le_sum (s := univ) (fun j _ => pt j)
    rw [G.budget, sum_sub_distrib, ← mul_sum, sum_add_distrib] at hs
    change 8 * (G.Q + G.T) - G.T ≤ 37 at hs
    have := floor8 i hi
    omega
  · have ho (j : V) (ne : i ≠ j) : -1 ≤ G.x j := by
      have hp := pair_bound G.qcost ne
      rw [sum_add_distrib, hi] at hp
      change _ ≤ G.Q + G.T at hp
      have := G.xm2 mx j
      by_contra! h'
      rw [show G.x j = -2 by omega] at hp
      linarith
    have pt (j : V) : (if i = j then G.w i + 8 else 0) - G.x j ≤
        3 * G.x j ^ 2 + G.w j - 2 := by
      by_cases e : i = j
      · subst j; rw [if_pos rfl, hi]; linarith
      have := ho j e
      have := mx j
      have := G.cost j
      have := G.w0 j
      rw [if_neg e]
      interval_cases G.x j <;> norm_num at * <;> omega
    have hs := sum_le_sum (s := univ) (fun j _ => pt j)
    rw [G.budget, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)] at hs
    change G.w i + 8 - G.T ≤ 37 at hs
    have ht := G.qt i
    rw [hi] at ht
    linarith [lb i hi, G.Rlo i (-1) ho]

end IdentitiesCore.BookGraph37
