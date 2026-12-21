import Parity

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


def X := univ.filter fun i => G.x i = -1
def Y := G.Xᶜ
def h : ℤ := G.X.card
def N (i : V) (s : Finset V) := ∑ j ∈ s, G.A i j
def D (i : V) (s : Finset V) := ∑ j ∈ s, G.E i j
def z (i : V) := G.w i / 2 - 1 - G.x i
def Z (i : V) := ∑ j, G.A i j * G.z j
def m := ∑ i, G.z i

lemma splitXY (f : V → ℤ) : (∑ i ∈ G.X, f i) + ∑ i ∈ G.Y, f i = ∑ i, f i :=
  sum_add_sum_compl G.X f

lemma sizes : (G.Y.card : ℤ) = 37 - G.h := by
  have := G.splitXY (fun _ => 1)
  simp [h] at *
  omega

lemma switch (s t : Finset V) (f : V → V → ℤ) (hs : ∀ i j, f i j = f j i) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f j i := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j

lemma row0 {s : Finset V} {f : V → ℤ} (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0)
    {i : V} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum (f := f) h hi).trans hs.le) (h i hi)

lemma eqrow {s : Finset V} {f g : V → ℤ} (h : ∀ i ∈ s, f i ≤ g i)
    (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) {i : V} (hi : i ∈ s) : f i = g i := by
  by_contra hn
  exact (not_lt_of_ge hs) (sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) hn⟩)

lemma n0 (i : V) (s : Finset V) : 0 ≤ G.N i s := sum_nonneg fun j _ => G.a0 i j
lemma d0 (i : V) (s : Finset V) : 0 ≤ G.D i s := sum_nonneg fun j _ => G.E_nonneg i j
lemma dLe (i : V) {s : Finset V} {j : V} (hj : j ∈ s) : G.E i j ≤ G.D i s :=
  single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) hj
lemma dW (i : V) (s : Finset V) : G.D i s ≤ G.w i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => G.E_nonneg i j)
lemma nLe (i : V) (s : Finset V) : G.N i s ≤ s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [N] using sum_le_sum hb
lemma nLt (i : V) {s : Finset V} (hi : i ∈ s) : G.N i s < s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [N] using sum_lt_sum hb ⟨i, hi, by rw [G.loopless]; decide⟩
lemma xX {i : V} (hi : i ∈ G.X) : G.x i = -1 := (mem_filter.mp hi).2
lemma degX {i : V} (hi : i ∈ G.X) : G.deg i = 16 := by
  have := G.xX hi; unfold x at *; omega
lemma xy (i : V) : i ∈ G.X ∨ i ∈ G.Y := by simp [Y, or_not]
lemma zw (i : V) : G.w i = 2 * G.z i + 2 + 2 * G.x i := by
  have := G.w_even i
  unfold z; omega

lemma xs (f : V → ℤ) (cx : ∀ i, G.x i = -1 ∨ G.x i = 0) :
    ∑ j, f j * G.x j = -(∑ j ∈ G.X, f j) := by
  unfold X
  rw [sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rcases cx j with e|e <;> simp [e]

structure Classes (G : BookGraph37) : Prop where
  range : ∀ i, G.x i = -1 ∨ G.x i = 0
  nonreg : ∃ i, G.x i = 0

namespace Classes
variable {G : BookGraph37} (C : Classes G)
include C

lemma xY {i : V} (hi : i ∈ G.Y) : G.x i = 0 :=
  (C.range i).resolve_left fun e => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, e⟩)
lemma degY {i : V} (hi : i ∈ G.Y) : G.deg i = 17 := by
  have := C.xY hi; unfold x at *; omega
lemma z0 (i : V) : 0 ≤ G.z i := by
  have := G.zw i
  rcases C.range i with e|e
  · have := G.w0 i; omega
  · have := G.oddFloor i (by rw [e]; decide); omega

lemma TH : G.T = -G.h := by simpa [T, h] using G.xs (fun _ => 1) C.range
lemma QH : G.Q = G.h := by
  have he (i : V) : G.x i ^ 2 = -G.x i := by rcases C.range i with e|e <;> rw [e] <;> decide
  unfold Q; simp_rw [he, sum_neg_distrib]; change -G.T = _; rw [C.TH, neg_neg]

lemma hRange : 1 ≤ G.h ∧ G.h ≤ 35 ∧ G.h % 2 = 1 := by
  obtain ⟨i, hi⟩ := C.nonreg
  have hy : i ∈ G.Y := mem_compl.mpr (fun e => by have := G.xX e; omega)
  have := card_pos.mpr (show G.Y.Nonempty from ⟨_, hy⟩)
  have := G.sizes
  have := G.T_odd
  have := C.TH
  have : 0 ≤ G.h := Int.natCast_nonneg _
  omega

lemma mass : 2 * G.m = 37 - G.h := by
  have hw : G.W = ∑ i, (2 * G.z i + 2 + 2 * G.x i) := sum_congr rfl fun i _ => G.zw i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hw
  change G.W = 2 * G.m + 37 * 2 + 2 * G.T at hw
  rw [G.compass_global, C.TH, C.QH] at hw
  omega

lemma sX (i : V) : G.S i = -G.N i G.X := G.xs (G.A i) C.range

lemma tx {i : V} (hi : i ∈ G.X) : 2 * G.N i G.X = 2 * G.z i + G.h - 5 := by
  have hc := G.compass_row i
  have hw := G.zw i
  rw [G.xX hi, C.sX, C.TH] at hc
  rw [G.xX hi] at hw
  linarith

lemma ty {i : V} (hi : i ∈ G.Y) : 2 * G.N i G.X = 2 * G.z i + G.h - 1 := by
  have hc := G.compass_row i
  have hw := G.zw i
  rw [C.xY hi, C.sX, C.TH] at hc
  rw [C.xY hi] at hw
  linarith

lemma balance (i : V) :
    4 * G.Z i + 4 * G.deg i + 4 * G.S i =
    123 - 37 * G.x i - 9 * G.x i ^ 2 - 2 * G.x i ^ 3 -
    5 * G.h - 2 * G.S i - (7 + 2 * G.x i) * G.w i - 4 * G.D i G.X := by
  have hu : G.U i = -G.S i := by
    unfold U S; rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rcases C.range j with e|e <;> rw [e] <;> ring
  have hr : G.R i = -G.D i G.X := G.xs (G.E i) C.range
  have e (j : V) : G.A i j * G.w j =
      2 * (G.A i j * G.z j) + 2 * G.A i j + 2 * (G.A i j * G.x j) := by rw [G.zw]; ring
  have hw := G.two_Aw_identity i
  simp only [e, sum_add_distrib, ← mul_sum, C.TH, C.QH, hu, hr] at hw
  change 2 * (2 * G.Z i + 2 * G.deg i + 2 * G.S i) = _ at hw
  linarith

lemma zx {i : V} (hi : i ∈ G.X) : G.m - G.z i - G.Z i = G.D i G.X := by
  have hb := C.balance i
  rw [G.degX hi, G.zw, G.xX hi, C.sX] at hb
  linarith [C.mass, C.tx hi]

lemma zy {i : V} (hi : i ∈ G.Y) :
    2 * G.Z i = 19 - G.h - 4 * G.z i - 2 * G.D i G.X := by
  have hb := C.balance i
  rw [C.degY hi, G.zw, C.xY hi, C.sX] at hb
  linarith [C.ty hi]

end Classes

lemma sumA (i : V) : G.N i G.X + G.N i G.Y = G.deg i := G.splitXY (G.A i)
lemma wx {i : V} (hi : i ∈ G.X) : G.w i = 2 * G.z i := by
  rw [G.zw, G.xX hi]; ring

lemma const_sum (s : Finset V) (b : ℤ) : ∑ _ ∈ s, b = (s.card : ℤ) * b := by simp

lemma zlow (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) :
    b * G.N i G.X ≤ ∑ j ∈ G.X, G.A i j * G.z j := by
  unfold N
  rw [mul_sum]
  exact sum_le_sum fun j hj => by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (lo j hj) (G.a0 i j)

namespace Classes
variable {G : BookGraph37} (C : Classes G)
include C

lemma wy {i : V} (hi : i ∈ G.Y) : G.w i = 2 * G.z i + 2 := by rw [G.zw, C.xY hi]; ring

lemma redZ {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) (a : G.A i j = 1) :
    1 ≤ G.z i + G.z j := by
  have b := G.red_bound j i (by rw [G.symm, a])
  rw [C.xY hj, G.xX hi, C.sX, C.sX, C.wy hj] at b
  linarith [C.ty hj, C.tx hi, G.E_nonneg j i]

lemma xpos (i : V) (hi : i ∈ G.X) : 1 ≤ G.z i := by
  have txi := C.tx hi
  have := G.n0 i G.X
  have := C.z0 i
  by_contra! h
  have hi0 : G.z i = 0 := by omega
  have hi5 : 5 ≤ G.h := by omega
  have lo (j : V) (hj : j ∈ G.Y) : G.A i j ≤ G.z j := by
    have := C.z0 j
    rcases G.zero_one i j with a|a
    · omega
    · have := C.redZ hi hj a; omega
  have hy : G.m ≤ ∑ j ∈ G.Y, G.z j := by
    have hb : G.N i G.Y ≤ ∑ j ∈ G.Y, G.z j := sum_le_sum lo
    have := G.sumA i
    have := G.degX hi
    have := C.mass
    omega
  have hzx : ∑ j ∈ G.X, G.z j = 0 := by
    have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
    have := sum_nonneg (s := G.X) (fun j _ => C.z0 j)
    omega
  have y1 (j : V) (hj : j ∈ G.Y) : (1 : ℤ) ≤ G.z j := by
    by_contra! he
    have h0 : G.N j G.X = 0 := by
      apply sum_eq_zero
      intro k hk
      have := row0 (f := G.z) (fun l _ => C.z0 l) hzx hk
      rcases G.zero_one j k with a|a
      · exact a
      · have := C.redZ hk hj (by rw [G.symm, a]); omega
    have := C.ty hj
    have := C.z0 j
    omega
  have hs := sum_le_sum y1
  rw [const_sum, G.sizes] at hs
  have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
  have := C.mass
  have := C.hRange
  omega

lemma zlower (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) : b * G.N i G.X ≤ G.Z i := by
  unfold Z
  rw [← G.splitXY]
  exact (G.zlow i b lo).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (C.z0 j)))

lemma missing {i : V} (hi : i ∈ G.X) :
    G.h - 1 - G.N i G.X ≤ G.D i G.X := by
  have aux (j : V) : 0 ≤ G.z j - G.A i j * G.z j - (if i = j then G.z i else 0) := by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with a|a <;> simp [h, a, C.z0]
  have pt (j : V) (hj : j ∈ G.X) :
      1 - G.A i j - (if i = j then (1 : ℤ) else 0) ≤
      G.z j - G.A i j * G.z j - (if i = j then G.z i else 0) := by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with a|a <;> simp [h, a, C.xpos j hj]
  have hs := (sum_le_sum pt).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => aux j))
  simp only [sum_sub_distrib, sum_ite_eq, hi, mem_univ, if_true, const_sum] at hs
  change G.h * 1 - G.N i G.X - 1 ≤ G.m - G.Z i - G.z i at hs
  linarith [C.zx hi]

lemma twoX (hh : 5 ≤ G.h) (i : V) (hi : i ∈ G.X) : 2 ≤ G.z i := by
  have := C.missing hi
  have := G.dW i G.X
  have := G.wx hi
  have := C.tx hi
  omega

lemma zeroY (hh : 5 ≤ G.h) (i : V) (hi : i ∈ G.Y) : G.z i = 0 := by
  have := C.zlower i 2 (C.twoX hh)
  have := C.ty hi
  have := C.zy hi
  have := G.d0 i G.X
  have := C.z0 i
  omega

lemma small : G.h = 1 ∨ G.h = 3 ∨ G.h = 5 := by
  have hr := C.hRange
  by_contra! hn
  have h7 : 7 ≤ G.h := by omega
  have h5 : 5 ≤ G.h := by omega
  have hle : G.h ≤ 7 := by
    obtain ⟨i, hi⟩ := C.nonreg
    have hy : i ∈ G.Y := mem_compl.mpr (fun e => by have := G.xX e; omega)
    have := C.zlower i 2 (C.twoX h5)
    have := C.ty hy
    have := C.zy hy
    have := G.d0 i G.X
    have := C.z0 i
    omega
  have eq (j : V) (hj : j ∈ G.X) : G.z j = 2 := by
    have pos : 0 < G.N j G.Y := by
      have hb : G.N j G.X ≤ G.h := G.nLe j _
      have := G.sumA j
      have := G.degX hj
      omega
    obtain ⟨i, hi, ha⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt pos)
    have pt (k : V) (hk : k ∈ G.X) : 2 * G.A i k ≤ G.A i k * G.z k := by
      rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (C.twoX h5 k hk) (G.a0 i k)
    have hs : ∑ k ∈ G.X, G.A i k * G.z k ≤ ∑ k ∈ G.X, 2 * G.A i k := by
      have aux : ∑ k ∈ G.X, G.A i k * G.z k ≤ G.Z i := by
        unfold Z; rw [← G.splitXY]
        exact le_add_of_nonneg_right (sum_nonneg fun k _ => mul_nonneg (G.a0 i k) (C.z0 k))
      rw [← mul_sum]
      change _ ≤ 2 * G.N i G.X
      have := C.ty hi
      have := C.zy hi
      have := G.d0 i G.X
      have := C.z0 i
      omega
    have e := eqrow pt hs hj
    rw [G.symm i j, (G.zero_one j i).resolve_left ha] at e
    omega
  have hs := G.splitXY G.z
  rw [sum_congr rfl eq, sum_congr (s₁ := G.Y) rfl (C.zeroY h5), const_sum, const_sum] at hs
  change G.h * 2 + _ * 0 = G.m at hs
  have := C.mass
  omega

end Classes

end IdentitiesCore.BookGraph37
