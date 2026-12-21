import IdentitiesCore
open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


lemma tight {f g : V → ℤ} (h : ∀ i, f i ≤ g i) (hs : ∑ i, g i ≤ ∑ i, f i)
    (i : V) : f i = g i := by
  by_contra hn
  exact (not_lt_of_ge hs) (sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) hn⟩)

lemma zero_row {f : V → ℤ} (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0)
    (i : V) : f i = 0 := by
  exact le_antisymm ((single_le_sum (f := f) (fun j _ => h j) (mem_univ i)).trans hs.le) (h i)

lemma even_sum (f : V → V → ℤ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) : ∃ n : ℤ, ∑ i, ∑ j, f i j = 2 * n := by
  let g := fun i j => if i < j then f i j else 0
  refine ⟨∑ i, ∑ j, g i j, ?_⟩
  have he : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · simp [g, h, not_lt_of_ge h.le]
    · subst j; simp [hd, g]
    · simp [g, h, not_lt_of_ge h.le, hs i j]
  calc
    _ = ∑ i, ∑ j, (g i j + g j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => g j i), two_mul]

lemma T_odd : G.T % 2 = 1 := by
  obtain ⟨n, hn⟩ := even_sum G.A G.symm G.loopless
  simp only [T, x, deg, sum_sub_distrib, hn, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  omega

lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
lemma w0 (i : V) : 0 ≤ G.w i := sum_nonneg fun j _ => G.E_nonneg i j
lemma ed (i : V) : G.E i i = 0 := by simp [E]
lemma a2s (i j : V) : G.A2 i j = G.A2 j i := by
  apply sum_congr rfl
  intro k _
  rw [G.symm i k, G.symm k j, mul_comm]

lemma es (i j : V) : G.E i j = G.E j i := by
  unfold E
  simp only [eq_comm (a := i), G.symm i j, G.a2s i j, add_comm (G.deg i)]

lemma w_even (i : V) : G.w i % 2 = 0 := by
  rw [G.compass_row, sq]
  have hm := Int.mul_emod (G.x i) (G.x i) 2
  have := G.T_odd
  rcases show G.x i % 2 = 0 ∨ G.x i % 2 = 1 by omega with h|h <;> rw [h] at hm <;> omega

def AE (i j : V) := ∑ k, G.A i k * G.E j k
lemma ae0 (i j : V) : 0 ≤ G.AE i j :=
  sum_nonneg fun k _ => mul_nonneg (G.a0 i k) (G.E_nonneg j k)

lemma ae_le (i j : V) : G.AE i j + G.E j i ≤ G.w j := by
  have hb : ∀ k, G.A i k * G.E j k + (if i = k then G.E j i else 0) ≤ G.E j k := by
    intro k
    by_cases h : i = k
    · subst k; simp [G.loopless]
    · rcases G.zero_one i k with a|a <;> simp [h, a, G.E_nonneg]
  simpa [sum_add_distrib, AE, w] using sum_le_sum (s := univ) (fun k _ => hb k)

lemma redParity (i : V) : (G.AE i i - G.deg i) % 2 = 0 := by
  obtain ⟨n, hn⟩ := even_sum (fun j k => G.A i j * (G.A j k * G.A k i))
    (by intro j k; rw [G.symm j k, G.symm k i, G.symm j i]; ring)
    (by intro j; simp [G.loopless])
  have he : ∀ j, G.A i j * G.E i j = 5 * G.A i j - G.A i j * G.A2 j i := by
    intro j
    rcases G.zero_one i j with a|a
    · simp [a]
    have h : i ≠ j := by rintro rfl; simp [G.loopless] at a
    simp [E, h, a, G.a2s i j]
  simp only [← mul_sum] at hn
  unfold AE deg
  simp_rw [he, sum_sub_distrib, ← mul_sum, A2, hn]
  omega

lemma redPos (i : V) (h : G.x i % 2 = 0) : 1 ≤ G.AE i i := by
  unfold x at h
  have := G.redParity i
  have := G.ae0 i i
  omega

lemma oddFloor (i : V) (h : G.x i % 2 = 0) : 2 ≤ G.w i := by
  have := G.redPos i h
  have := G.ae_le i i
  have := G.ed i
  have := G.w_even i
  omega

lemma commutator_eq (i j : V) :
    G.AE i j - G.AE j i =
    (G.x i - G.x j) * (G.A i j + G.A2 i j - 7) + G.S i - G.S j := by
  have hc : ∑ k, G.A i k * G.A2 j k = ∑ k, G.A j k * G.A2 i k := by
    simp only [A2, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [G.symm k l]; ring
  have expand (u v : V) :
      ∑ k, G.A u k * G.A2 v k =
        (10 + G.x v) * G.deg u + G.S u - (5 + G.x v) * G.A2 u v -
        (∑ k, G.x k * G.A u k * G.A v k) + G.A u v * (7 - G.x v) - G.AE u v := by
    have row (k : V) : G.A u k * G.A2 v k =
        (10 + G.x v) * G.A u k + G.A u k * G.x k -
        (5 + G.x v) * (G.A u k * G.A k v) - G.x k * G.A u k * G.A v k +
        (if v = k then G.A u k * (7 - G.x v) else 0) - G.A u k * G.E v k := by
      rw [G.A2_eq, G.symm k v]
      split_ifs <;> ring
    simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp [deg, S, A2, AE]
  have flip : (∑ k, G.x k * G.A j k * G.A i k) = ∑ k, G.x k * G.A i k * G.A j k :=
    sum_congr rfl fun k _ => by ring
  rw [expand, expand, flip, G.a2s j i, G.symm j i,
    show G.deg i = 17 + G.x i by simp [x], show G.deg j = 17 + G.x j by simp [x]] at hc
  linear_combination -hc

lemma red_bound (i j : V) (a : G.A i j = 1) :
    -G.w i + G.E i j ≤ (G.x i - G.x j) * (-1 - G.E i j) + G.S i - G.S j := by
  have h : i ≠ j := by rintro rfl; simp [G.loopless] at a
  have h2 : G.A2 i j = 5 - G.E i j := by rw [G.A2_eq, a, if_neg h]; ring
  have hc := G.commutator_eq i j
  rw [a, h2, show (1 : ℤ) + (5 - G.E i j) - 7 = -1 - G.E i j by ring] at hc
  have := G.ae_le j i
  have := G.ae0 i j
  omega

end IdentitiesCore.BookGraph37
