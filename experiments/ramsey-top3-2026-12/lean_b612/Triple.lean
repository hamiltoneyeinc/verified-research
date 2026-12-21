import TwoClass

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


lemma swapAZ : ∑ i ∈ G.X, G.Z i = ∑ j, G.z j * G.N j G.X := by
  unfold Z N
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [G.symm i j, mul_comm]

lemma extD : ∑ i ∈ G.X, G.D i G.Y = ∑ j ∈ G.Y, G.D j G.X :=
  switch _ _ G.E G.es

lemma sumD (i : V) : G.D i G.X + G.D i G.Y = G.w i := G.splitXY (G.E i)

def crossD := ∑ i ∈ G.X, G.D i G.Y
lemma cross0 : 0 ≤ G.crossD := sum_nonneg fun _ _ => G.d0 _ _

namespace Classes
variable {G : BookGraph37} (C : Classes G)
include C

lemma tx3 (h : G.h = 3) {i : V} (hi : i ∈ G.X) : G.N i G.X = G.z i - 1 := by
  have := C.tx hi; omega
lemma ty3 (h : G.h = 3) {i : V} (hi : i ∈ G.Y) : G.N i G.X = G.z i + 1 := by
  have := C.ty hi; omega

lemma moments (h : G.h = 3) : G.crossD =
    (∑ i ∈ G.X, G.z i ^ 2) + (∑ i ∈ G.Y, G.z i * (G.z i - 1)) - 17 := by
  have hm : G.m = 17 := by have := C.mass; omega
  have p (i : V) (hi : i ∈ G.X) : G.D i G.Y = 3 * G.z i + G.Z i - 17 := by
    linarith [G.sumD i, C.zx hi, G.wx hi]
  have px (i : V) (hi : i ∈ G.X) : G.z i * G.N i G.X = G.z i ^ 2 - G.z i := by
    rw [C.tx3 h hi]; ring
  have py (i : V) (hi : i ∈ G.Y) :
      G.z i * G.N i G.X = G.z i * (G.z i - 1) + 2 * G.z i := by rw [C.ty3 h hi]; ring
  have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
  unfold crossD
  rw [sum_congr rfl p, sum_sub_distrib, sum_add_distrib, ← mul_sum, G.swapAZ,
    ← G.splitXY (fun j => G.z j * G.N j G.X), sum_congr rfl px, sum_congr rfl py,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, const_sum]
  unfold BookGraph37.h at h
  linarith

lemma empty3 (h : G.h = 3) (lo : ∀ i ∈ G.X, G.z i = 1) : False := by
  have xsum : ∑ i ∈ G.X, G.z i = 3 := by
    rw [sum_congr rfl lo, const_sum, mul_one]; exact h
  have xsq : ∑ i ∈ G.X, G.z i ^ 2 = 3 := by
    rw [← xsum]; exact sum_congr rfl fun i hi => by rw [lo i hi]; decide
  have ysum : ∑ i ∈ G.Y, G.z i = 14 := by
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
    have := C.mass; omega
  have hl (i : V) (hi : i ∈ G.Y) : G.z i * (G.z i - 1) ≤ G.z i := by
    have hu : G.N i G.X ≤ G.h := G.nLe i _
    have := C.ty3 h hi
    have := C.z0 i
    nlinarith
  have ht := C.moments h
  have := sum_le_sum hl
  have := G.cross0
  have he : G.crossD = 0 := by omega
  have evenY (i : V) (hi : i ∈ G.Y) : G.z i = 2 * (G.z i / 2) := by
    have ee := eqrow hl (by omega) hi
    have : G.z i = 0 ∨ G.z i = 2 := by
      apply mul_eq_zero.mp (show G.z i * (G.z i - 2) = 0 by linarith) |>.imp_right
      omega
    omega
  obtain ⟨i, hi, hz⟩ : ∃ i ∈ G.Y, G.z i = 0 := by
    by_contra! hne
    have hb := sum_le_sum (s := G.Y) (f := fun _ => (1 : ℤ)) (g := G.z)
      (fun j hj => by have := hne j hj; have := C.z0 j; omega)
    rw [const_sum, G.sizes] at hb; omega
  unfold crossD at he
  rw [G.extD] at he
  have hd := row0 (f := fun j => G.D j G.X) (fun j _ => G.d0 j _) he hi
  have hx : ∑ j ∈ G.X, G.A i j * G.z j = G.N i G.X :=
    sum_congr rfl fun j hj => by rw [lo j hj, mul_one]
  have hy : ∑ j ∈ G.Y, G.A i j * G.z j = 2 * ∑ j ∈ G.Y, G.A i j * (G.z j / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by linear_combination G.A i j * evenY j hj
  have b := C.zy hi
  unfold Z at b
  rw [← G.splitXY, hx, hy, C.ty3 h hi] at b
  omega

lemma nonempty3 (h : G.h = 3) (ne : 4 < ∑ j ∈ G.X, G.z j)
    (i : V) (hi : i ∈ G.Y) : G.z i = 0 ∨ G.z i = 1 := by
  have hc : G.N i G.X ≤ G.h := G.nLe i _
  have := C.z0 i
  have := C.ty3 h hi
  by_contra! hn
  have h2 : G.z i = 2 := by omega
  have allX (j : V) (hj : j ∈ G.X) : G.A i j = 1 := by
    have p (k : V) (_ : k ∈ G.X) : G.A i k ≤ 1 := by rcases G.zero_one i k with a|a <;> omega
    apply eqrow p _ hj
    rw [const_sum, mul_one]
    change G.h ≤ G.N i G.X
    omega
  have lo : ∑ j ∈ G.X, G.z j ≤ G.Z i := by
    unfold Z; rw [← G.splitXY]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (C.z0 j))
    exact le_of_eq (sum_congr rfl fun j hj => by rw [allX j hj, one_mul])
  have := C.zy hi
  have := G.d0 i G.X
  omega

omit C in
lemma path3 (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hx : G.X = {a,b,c}) (ea : G.A a b = 0) (eb : G.A a c = 1)
    (za : G.z a = 2) (zb : G.z b = 2) (zc : G.z c = 3)
    (hd : G.crossD = 0) : False := by
  have hd0 (i : V) (hi : i ∈ G.X) : G.D i G.Y = 0 :=
    row0 (f := fun j => G.D j G.Y) (fun j _ => G.d0 j _) hd hi
  have eq (i : V) (hi : i ∈ G.X) : G.D i G.X = 2 * G.z i := by
    linarith [hd0 i hi, G.sumD i, G.wx hi]
  have ha : a ∈ G.X := by simp [hx]
  have p := eq a ha
  have q := eq b (by simp [hx])
  have r := eq c (by simp [hx])
  simp [D, hx, ab, ac, bc, G.ed, G.es b a, G.es c a, G.es c b, za, zb, zc] at p q r
  have re : G.AE a a = G.E a c := by
    unfold AE
    rw [← G.splitXY]
    have hy (j : V) (hj : j ∈ G.Y) : G.A a j * G.E a j = 0 := by
      rw [row0 (f := G.E a) (fun k _ => G.E_nonneg a k) (hd0 a ha) hj, mul_zero]
    rw [sum_eq_zero hy]; simp [hx, ab, ac, bc, G.ed, ea, eb]
  have := G.redParity a
  have := G.degX ha
  omega

end Classes

end IdentitiesCore.BookGraph37
