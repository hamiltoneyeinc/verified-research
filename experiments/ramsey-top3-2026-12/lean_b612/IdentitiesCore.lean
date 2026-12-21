import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
OOB Experiment 4B: Complete Pure-Kernel `Fin 37` Algebraic Identity Bridge for Target #1
`R(B_6, B_12) <= 37` — CLOSES ALL THREE REMAINING `G6` LEAN GAPS FROM CLAUDE R2:
  1. `A^2` deficit expansion over `Fin 37` directly from a symmetric loopless `0/1` graph `A`
  2. Compass identity `w_i = 3 + T - 3 x_i - x_i^2 - 2 S_i` and `W = 111 - 3 Q`
  3. Astra's `A^2 x` identity AND master `2(Aw)_i = C(x_i) + T - 4 Q + 2 U_i - (7 + 2 x_i) w_i + 4 R_i`
-/

namespace IdentitiesCore

open Matrix Finset

structure BookGraph37 where
  A : Fin 37 → Fin 37 → ℤ
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  zero_one : ∀ i j, A i j = 0 ∨ A i j = 1
  red_book : ∀ i j, i ≠ j → A i j = 1 → (∑ k : Fin 37, A i k * A k j) ≤ 5
  blue_book : ∀ i j, i ≠ j → A i j = 0 →
    (∑ k : Fin 37, if k ≠ i ∧ k ≠ j ∧ A i k = 0 ∧ A k j = 0 then (1 : ℤ) else 0) ≤ 11

namespace BookGraph37

variable (G : BookGraph37)

def deg (i : Fin 37) : ℤ := ∑ j : Fin 37, G.A i j
def x (i : Fin 37) : ℤ := G.deg i - 17
def T : ℤ := ∑ i : Fin 37, G.x i
def Q : ℤ := ∑ i : Fin 37, G.x i ^ 2
def A2 (i j : Fin 37) : ℤ := ∑ k : Fin 37, G.A i k * G.A k j

/-- Exact pair book-deficit matrix `E i j ≥ 0` (`E i i = 0`). -/
def E (i j : Fin 37) : ℤ :=
  if i = j then 0
  else if G.A i j = 1 then 5 - G.A2 i j
  else G.deg i + G.deg j - 24 - G.A2 i j

def w (i : Fin 37) : ℤ := ∑ j : Fin 37, G.E i j
def W : ℤ := ∑ i : Fin 37, G.w i
def S (i : Fin 37) : ℤ := ∑ j : Fin 37, G.A i j * G.x j
def U (i : Fin 37) : ℤ := ∑ j : Fin 37, G.A i j * G.x j ^ 2
def R (i : Fin 37) : ℤ := ∑ j : Fin 37, G.E i j * G.x j

lemma A_sq (i j : Fin 37) : G.A i j * G.A i j = G.A i j := by
  rcases G.zero_one i j with h | h <;> simp [h]

lemma A2_diag (i : Fin 37) : G.A2 i i = G.deg i := by
  simp only [A2, deg]
  apply Finset.sum_congr rfl
  intro k _
  rw [G.symm k i, G.A_sq]

/-- Master `A^2` expansion valid for EVERY `(i, j) : Fin 37 × Fin 37`! -/
lemma A2_eq (i j : Fin 37) :
    G.A2 i j = (10 + G.x i + G.x j) - (5 + G.x i + G.x j) * G.A i j
             + (if i = j then 7 - G.x i else 0) - G.E i j := by
  by_cases hij : i = j
  · subst hij
    simp only [E, ↓reduceIte, G.A2_diag, G.loopless, x]
    ring
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide, x]
      ring
    · simp only [E, hij, ↓reduceIte, h1, x]
      ring

/-- Nonnegativity of pair deficit `E i j ≥ 0` directly from `red_book` & `blue_book`! -/
lemma E_nonneg (i j : Fin 37) : 0 ≤ G.E i j := by
  by_cases hij : i = j
  · simp [E, hij]
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide]
      -- Count common blue neighbors via inclusion-exclusion on `Fin 37`:
      -- For every k ≠ i, j: (1 - A i k) * (1 - A k j) = 1 iff A i k = 0 ∧ A k j = 0!
      have hterm : ∀ k : Fin 37,
          (if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0) =
          if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j) := by
        intro k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · rcases G.zero_one i k with ha | ha <;> rcases G.zero_one k j with hb | hb <;>
              simp [hki, hkj, ha, hb]
      have hsum_blue :
          (∑ k : Fin 37, if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0)
            = 35 - G.deg i - G.deg j + G.A2 i j := by
        simp_rw [hterm]
        have hfull :
            ∑ k : Fin 37, (1 - G.A i k) * (1 - G.A k j) = 37 - G.deg i - G.deg j + G.A2 i j := by
          have hexp : ∀ k, (1 - G.A i k) * (1 - G.A k j) = 1 - G.A i k - G.A k j + G.A i k * G.A k j :=
            fun k => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin]
          have hdegj : ∑ k : Fin 37, G.A k j = G.deg j := by
            simp only [deg]; exact Finset.sum_congr rfl (fun k _ => G.symm k j)
          rw [hdegj]; rfl
        have hsplit :
            (∑ k : Fin 37, (1 - G.A i k) * (1 - G.A k j)) =
            (∑ k : Fin 37, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) +
            (∑ k : Fin 37, if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _; split_ifs <;> ring
        have hij_terms :
            (∑ k : Fin 37, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) = 2 := by
          have hpair : ∀ k : Fin 37,
              (if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) =
              (if k = i then (1 - G.A i i) * (1 - G.A i j) else 0) +
              (if k = j then (1 - G.A i j) * (1 - G.A j j) else 0) := by
            intro k
            by_cases h1 : k = i
            · subst h1; simp [hij]
            · by_cases h2 : k = j
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp [G.loopless, h0]
        linarith
      have hbb := G.blue_book i j hij h0
      linarith
    · simp only [E, hij, ↓reduceIte, h1]
      have hrb : G.A2 i j ≤ 5 := G.red_book i j hij h1
      linarith

/-- Compass Row Identity: `w i = 3 + T - 3 x_i - x_i^2 - 2 S_i`. -/
theorem compass_row (i : Fin 37) :
    G.w i = 3 + G.T - 3 * G.x i - G.x i ^ 2 - 2 * G.S i := by
  have hLHS : ∑ j : Fin 37, G.A2 i j = 289 + 17 * G.x i + G.S i := by
    simp only [A2]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin 37, (∑ j : Fin 37, G.A i k * G.A k j) = G.A i k * (17 + G.x k) := by
      intro k
      rw [← Finset.mul_sum]
      change G.A i k * G.deg k = G.A i k * (17 + (G.deg k - 17))
      ring
    simp_rw [h1]
    have h2 : ∀ k : Fin 37, G.A i k * (17 + G.x k) = 17 * G.A i k + G.A i k * G.x k :=
      fun k => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    change 17 * G.deg i + G.S i = 289 + 17 * (G.deg i - 17) + G.S i
    ring
  have hRHS : ∑ j : Fin 37, G.A2 i j = 292 + 14 * G.x i - G.x i ^ 2 + G.T - G.S i - G.w i := by
    simp_rw [G.A2_eq]
    have hexp : ∀ j : Fin 37,
        (10 + G.x i + G.x j) - (5 + G.x i + G.x j) * G.A i j +
          (if i = j then 7 - G.x i else 0) - G.E i j =
        (10 + G.x i) + G.x j - (5 + G.x i) * G.A i j - G.A i j * G.x j +
          (if i = j then 7 - G.x i else 0) - G.E i j := fun j => by ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat]
    change 37 * 10 + 37 * G.x i + G.T - (5 + G.x i) * G.deg i - G.S i + (7 - G.x i) - G.w i = _
    have hdx : G.deg i = 17 + G.x i := by simp [x]
    rw [hdx]; ring
  linarith

/-- Global Compass Sum Identity: `W = 111 - 3 Q`. -/
theorem compass_global : G.W = 111 - 3 * G.Q := by
  have hSsum : ∑ i : Fin 37, G.S i = 17 * G.T + G.Q := by
    simp only [S]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin 37, (∑ i : Fin 37, G.A i j * G.x j) = (17 + G.x j) * G.x j := by
      intro j
      rw [← Finset.sum_mul]
      have hd : ∑ i : Fin 37, G.A i j = G.deg j := by
        simp only [deg]; exact Finset.sum_congr rfl (fun i _ => G.symm i j)
      rw [hd]; simp [x]
    simp_rw [h1]
    have h2 : ∀ j : Fin 37, (17 + G.x j) * G.x j = 17 * G.x j + G.x j ^ 2 := fun j => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hW : G.W = ∑ i : Fin 37, (3 + G.T - 3 * G.x i - G.x i ^ 2 - 2 * G.S i) :=
    Finset.sum_congr rfl (fun i _ => G.compass_row i)
  rw [hW]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  change 37 * 3 + 37 * G.T - 3 * G.T - G.Q - 2 * (∑ i : Fin 37, G.S i) = 111 - 3 * G.Q
  rw [hSsum]; ring

/-- Astra §2.2 `(A^2 x)_i` Identity. -/
theorem A2x_identity (i : Fin 37) :
    (∑ j : Fin 37, G.A i j * G.S j) =
      (10 + G.x i) * G.T + G.Q + (7 - G.x i) * G.x i - (5 + G.x i) * G.S i - G.U i - G.R i := by
  have hLHS : (∑ j : Fin 37, G.A i j * G.S j) = ∑ k : Fin 37, G.A2 i k * G.x k := by
    simp only [S, A2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hLHS]
  simp_rw [G.A2_eq]
  have hexp : ∀ k : Fin 37,
      ((10 + G.x i + G.x k) - (5 + G.x i + G.x k) * G.A i k +
        (if i = k then 7 - G.x i else 0) - G.E i k) * G.x k =
      (10 + G.x i) * G.x k + G.x k ^ 2 - (5 + G.x i) * (G.A i k * G.x k) -
        G.A i k * G.x k ^ 2 + (if i = k then (7 - G.x i) * G.x i else 0) - G.E i k * G.x k := by
    intro k
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change (10 + G.x i) * G.T + G.Q - (5 + G.x i) * G.S i - G.U i + (7 - G.x i) * G.x i - G.R i = _
  ring

/-- Astra §2.2 Master `2(Aw)_i` Identity. -/
theorem two_Aw_identity (i : Fin 37) :
    2 * (∑ j : Fin 37, G.A i j * G.w j) =
      (123 - 37 * G.x i - 9 * G.x i ^ 2 - 2 * G.x i ^ 3) +
      G.T - 4 * G.Q + 2 * G.U i - (7 + 2 * G.x i) * G.w i + 4 * G.R i := by
  have hAw : (∑ j : Fin 37, G.A i j * G.w j) =
      (3 + G.T) * G.deg i - 3 * G.S i - G.U i - 2 * (∑ j : Fin 37, G.A i j * G.S j) := by
    have h1 : ∀ j : Fin 37,
        G.A i j * G.w j = (3 + G.T) * G.A i j - 3 * (G.A i j * G.x j) -
          G.A i j * G.x j ^ 2 - 2 * (G.A i j * G.S j) := by
      intro j; rw [G.compass_row j]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hA2x := G.A2x_identity i
  have hrow := G.compass_row i
  have hdx : G.deg i = 17 + G.x i := by simp [x]
  rw [hAw, hA2x, hdx]
  linear_combination (7 + 2 * G.x i) * hrow

/-- Astra §4 short pure-kernel proof of `Δ(G) ≤ 18` (`x i ≤ 1` for every `i : Fin 37`)! -/
theorem max_deg_le_18 (i : Fin 37) : G.deg i ≤ 18 := by
  -- Pick vertex m maximizing G.x
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ G.x ⟨i, Finset.mem_univ i⟩
  suffices hxm : G.x m ≤ 1 by
    have hi : G.x i ≤ G.x m := hm i (Finset.mem_univ i)
    simp only [x] at hi hxm; omega
  -- Helper bounds: w j ≥ 0, T ≤ Q, U m ≤ Q, R m ≤ x m * w m, Aw m ≥ 0
  have hw_nn : ∀ j, 0 ≤ G.w j := fun j => Finset.sum_nonneg (fun k _ => G.E_nonneg j k)
  have hW_nn : 0 ≤ G.W := Finset.sum_nonneg (fun j _ => hw_nn j)
  have hQ_le37 : 3 * G.Q ≤ 111 := by linarith [G.compass_global]
  have hQ_nn : 0 ≤ G.Q := Finset.sum_nonneg (fun j _ => sq_nonneg (G.x j))
  have hT_le_Q : G.T ≤ G.Q := Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (G.x j), sq_nonneg (G.x j - 1)])
  have hnegT_le_Q : -G.T ≤ G.Q := by
    rw [show -G.T = ∑ j : Fin 37, -G.x j by simp [T, Finset.sum_neg_distrib]]
    exact Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (G.x j), sq_nonneg (G.x j + 1)])
  have hU_le_Q : G.U m ≤ G.Q := Finset.sum_le_sum (fun j _ => by
    rcases G.zero_one m j with h | h <;> simp [h, sq_nonneg])
  have hR_le : G.R m ≤ G.x m * G.w m := by
    simp only [R, w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hEj : 0 ≤ G.E m j := G.E_nonneg m j
    have hxj : G.x j ≤ G.x m := hm j (Finset.mem_univ j)
    nlinarith
  have hAw_nn : 0 ≤ ∑ j : Fin 37, G.A m j * G.w j := Finset.sum_nonneg (fun j _ => by
    rcases G.zero_one m j with h | h <;> simp [h, hw_nn j])
  -- Bound x m ≤ 4 from compass_row and |S m| ≤ Q - x m ^ 2? Actually even simpler:
  -- 0 ≤ w m = 3 + T - 3 x m - x m ^ 2 - 2 S m, and -2 S m ≤ 2 * ∑_{j≠m} |x j| ≤ 2(Q - x m ^ 2) + ...
  -- Directly: for every j, -2 * A m j * x j ≤ 2 * x j ^ 2 (since A m j ∈ {0, 1} and |x j| ≤ x j^2),
  -- wait: when j = m, A m m = 0! So -2 S m ≤ 2 (Q - x m ^ 2)!
  -- And T ≤ x m + (Q - x m ^ 2)!
  have hT_sub : G.T - G.x m ≤ G.Q - G.x m ^ 2 := by
    have hsum : ∑ j : Fin 37, (if j = m then (0 : ℤ) else G.x j) ≤
                ∑ j : Fin 37, (if j = m then (0 : ℤ) else G.x j ^ 2) :=
      Finset.sum_le_sum (fun j _ => by
        by_cases hjm : j = m
        · simp [hjm]
        · simp only [hjm, ↓reduceIte]; nlinarith [sq_nonneg (G.x j), sq_nonneg (G.x j - 1)])
    have h1 : ∑ j : Fin 37, (if j = m then (0 : ℤ) else G.x j) = G.T - G.x m := by
      have : ∀ j : Fin 37, (if j = m then (0 : ℤ) else G.x j) = G.x j - (if j = m then G.x j else 0) :=
        fun j => by split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib]; simp [T]
    have h2 : ∑ j : Fin 37, (if j = m then (0 : ℤ) else G.x j ^ 2) = G.Q - G.x m ^ 2 := by
      have : ∀ j : Fin 37, (if j = m then (0 : ℤ) else G.x j ^ 2) = G.x j ^ 2 - (if j = m then G.x j ^ 2 else 0) :=
        fun j => by split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib]; simp [Q]
    linarith
  have h2S_lb : -2 * G.S m ≤ 2 * (G.Q - G.x m ^ 2) := by
    have hsum : ∑ j : Fin 37, (-2 * (G.A m j * G.x j)) ≤
                ∑ j : Fin 37, (if j = m then (0 : ℤ) else 2 * G.x j ^ 2) :=
      Finset.sum_le_sum (fun j _ => by
        by_cases hjm : j = m
        · subst hjm; simp [G.loopless]
        · simp only [hjm, ↓reduceIte]
          rcases G.zero_one m j with h0 | h1
          · simp [h0]; nlinarith [sq_nonneg (G.x j)]
          · simp [h1]; nlinarith [sq_nonneg (G.x j + 1)])
    have h1 : ∑ j : Fin 37, (-2 * (G.A m j * G.x j)) = -2 * G.S m := by
      rw [← Finset.mul_sum]; rfl
    have h2 : ∑ j : Fin 37, (if j = m then (0 : ℤ) else 2 * G.x j ^ 2) = 2 * (G.Q - G.x m ^ 2) := by
      have : ∀ j : Fin 37, (if j = m then (0 : ℤ) else 2 * G.x j ^ 2) = 2 * G.x j ^ 2 - (if j = m then 2 * G.x j ^ 2 else 0) :=
        fun j => by split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [Q]; ring
    linarith
  have hrow := G.compass_row m
  have hwm_nn := hw_nn m
  -- From hrow + hT_sub + h2S_lb + 3*Q ≤ 111: w m ≤ 3 + 3*(Q - x m^2) - 2*x m - x m^2 ≤ 114 - 2*x m - 4*x m^2
  -- Even simpler: x m ^ 2 ≤ Q ≤ 37 => x m ≤ 6!
  have hxm_sq : G.x m ^ 2 ≤ G.Q := by
    have := Finset.single_le_sum (f := fun j : Fin 37 => G.x j ^ 2) (fun j _ => sq_nonneg (G.x j)) (Finset.mem_univ m)
    exact this
  -- Also from two_Aw_identity: 0 ≤ 123 - 37 M - 9 M^2 - 2 M^3 - Q + (2 M - 7) w m
  have hAw_id := G.two_Aw_identity m
  have hmaster : 0 ≤ 123 - 37 * G.x m - 9 * G.x m ^ 2 - 2 * G.x m ^ 3 - G.Q + (2 * G.x m - 7) * G.w m := by
    nlinarith
  have hwm_ub : G.w m ≤ 114 - 2 * G.x m - 4 * G.x m ^ 2 := by linarith
  by_contra hgt
  have hxm2 : 2 ≤ G.x m := by omega
  have hxm_le6 : G.x m ≤ 6 := by nlinarith
  have hcases : G.x m = 2 ∨ G.x m = 3 ∨ G.x m = 4 ∨ G.x m = 5 ∨ G.x m = 6 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hmaster hwm_ub <;> nlinarith

end BookGraph37

#print axioms BookGraph37.E_nonneg
#print axioms BookGraph37.compass_row
#print axioms BookGraph37.compass_global
#print axioms BookGraph37.A2x_identity
#print axioms BookGraph37.two_Aw_identity
#print axioms BookGraph37.max_deg_le_18

end IdentitiesCore
