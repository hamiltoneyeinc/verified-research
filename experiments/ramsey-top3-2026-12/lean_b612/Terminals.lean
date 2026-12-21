import Triple

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


lemma walks (s : Finset V) :
    ∑ i ∈ s, ∑ j ∈ s, G.A2 i j = ∑ k, G.N k s ^ 2 := by
  unfold A2
  simp_rw [sum_comm (s := s) (t := (univ : Finset V))]
  apply sum_congr rfl
  intro k _
  unfold N
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [G.symm i k, mul_sum]

lemma halfD (s : Finset V) {i : V} (hi : i ∈ s) :
    2 * G.D i s ≤ ∑ j ∈ s, G.D j s := by
  have he (j : V) (_ : j ∈ s) : G.E i j + (if i = j then G.D i s else 0) ≤ G.D j s := by
    by_cases h : i = j
    · subst j; simp [G.ed]
    rw [if_neg h, add_zero, G.es]
    exact G.dLe j hi
  have hs := sum_le_sum he
  rw [sum_add_distrib, sum_ite_eq, if_pos hi] at hs
  rw [two_mul]; exact hs

namespace Classes
variable {G : BookGraph37} (C : Classes G)
include C

lemma independent (s : Finset V) (hy : ∀ i ∈ s, i ∈ G.Y)
    (hw : ∀ i ∈ s, G.w i = 4) (hn : ∀ i ∈ s, G.N i s = 0)
    (hc : (s.card : ℤ) = 8) :
    2 * 280 - 8 * 3 ≤ ∑ k, (G.N k s ^ 2 - G.N k s) := by
  have pt (i : V) (hi : i ∈ s) : 10 * 7 - 3 + 17 ≤ ∑ j ∈ s, G.A2 i j := by
    have ha (j : V) (hj : j ∈ s) : G.A i j = 0 :=
      row0 (f := G.A i) (fun k _ => G.a0 i k) (hn i hi) hj
    have he (j : V) : G.A i j * G.E i j + (if j ∈ s then G.E i j else 0) ≤ G.E i j := by
      by_cases hj : j ∈ s
      · simp [hj, ha j hj]
      rcases G.zero_one i j with a|a <;> simp [hj, a, G.E_nonneg]
    have hs := sum_le_sum (s := univ) (fun j _ => he j)
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at hs
    change G.AE i i + G.D i s ≤ G.w i at hs
    have hb (j : V) (hj : j ∈ s) :
        G.A2 i j = 10 + (if i = j then 7 else 0) - G.E i j := by
      rw [G.A2_eq, C.xY (hy i hi), C.xY (hy j hj), ha j hj]
      simp
    rw [sum_congr rfl hb, sum_sub_distrib, sum_add_distrib, const_sum, hc, sum_ite_eq, if_pos hi]
    change _ ≤ 8 * 10 + 7 - G.D i s
    have := G.redPos i (by rw [C.xY (hy i hi)]; decide)
    have := hw i hi
    omega
  have hs := sum_le_sum pt
  rw [const_sum, hc, G.walks] at hs
  have total : ∑ k, G.N k s = 8 * 17 := by
    unfold N
    rw [switch _ _ _ G.symm, ← hc, ← const_sum]
    exact sum_congr rfl fun i hi => C.degY (hy i hi)
  rw [sum_sub_distrib, total]
  omega

lemma triangle (h : G.h = 3) (lo : ∀ i ∈ G.X, G.z i = 3)
    (hy : ∀ i ∈ G.Y, G.z i = 0 ∨ G.z i = 1) (hd : G.crossD = 10) : False := by
  let s := G.Y.filter fun j => G.z j = 1
  have sy (i : V) (hi : i ∈ s) := (mem_filter.mp hi).1
  have sz (i : V) (hi : i ∈ s) := (mem_filter.mp hi).2
  have xsum : ∑ i ∈ G.X, G.z i = 9 := by
    rw [sum_congr rfl lo, const_sum]; change G.h * 3 = 9; omega
  have ysum : ∑ i ∈ G.Y, G.z i = 8 := by
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
    have := C.mass; omega
  have hc : (s.card : ℤ) = 8 := by
    rw [← ysum, ← mul_one (s.card : ℤ), ← const_sum]
    unfold s
    rw [sum_filter]
    exact sum_congr rfl fun j hj => by rcases hy j hj with a|a <;> simp [a]
  have z (i : V) : G.Z i = 3 * G.N i G.X + G.N i s := by
    unfold Z N s
    rw [← G.splitXY, mul_sum, sum_filter]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [lo j hj, mul_comm]
    · exact sum_congr rfl fun j hj => by rcases hy j hj with a|a <;> simp [a]
  have yd (i : V) (hi : i ∈ G.Y) : G.N i s = 5 - 5 * G.z i - G.D i G.X := by
    linarith [z i, C.ty3 h hi, C.zy hi]
  have sn (i : V) (hi : i ∈ s) : G.N i s = 0 := by
    have := yd i (sy i hi)
    have := sz i hi
    have := G.n0 i s
    have := G.d0 i G.X
    omega
  have sw (i : V) (hi : i ∈ s) : G.w i = 4 := by rw [C.wy (sy i hi), sz i hi]; decide
  have lower := C.independent s sy sw sn hc
  have xd (i : V) (hi : i ∈ G.X) : G.N i s = 8 - G.D i G.X := by
    linarith [z i, C.tx3 h hi, C.zx hi, lo i hi, C.mass]
  have ax : ∑ i ∈ G.X, G.N i s = 16 := by
    unfold N
    rw [switch _ _ _ G.symm]
    have pt (i : V) (hi : i ∈ s) : G.N i G.X = 2 := by rw [C.ty3 h (sy i hi), sz i hi]; decide
    change ∑ i ∈ s, G.N i G.X = _
    rw [sum_congr rfl pt, const_sum, hc]; decide
  have dx : ∑ i ∈ G.X, G.D i G.X = 8 := by
    rw [sum_congr rfl xd, sum_sub_distrib, const_sum] at ax
    unfold BookGraph37.h at h
    omega
  have bx (i : V) (hi : i ∈ G.X) :
      G.N i s ^ 2 - G.N i s ≤ 11 * G.N i s - 32 := by
    have : G.D i G.X ≤ 4 := by have := G.halfD _ hi; omega
    nlinarith [xd i hi, G.d0 i G.X]
  have by' (i : V) (hi : i ∈ G.Y) :
      G.N i s ^ 2 - G.N i s ≤ 20 - 20 * G.z i - 7 * G.D i G.X := by
    have ht := yd i hi
    have hw := C.wy hi
    have := G.d0 i G.X
    have := G.dW i G.X
    have := G.n0 i s
    rcases hy i hi with a|a
    · nlinarith [show 3 ≤ G.N i s by omega, show G.N i s ≤ 5 by omega]
    · rw [show G.N i s = 0 by omega, show G.D i G.X = 0 by omega, a]; decide
  have ux : ∑ i ∈ G.X, (G.N i s ^ 2 - G.N i s) ≤ 2 * 40 := by
    refine (sum_le_sum bx).trans ?_
    rw [sum_sub_distrib, ← mul_sum, ax, const_sum]
    unfold BookGraph37.h at h; omega
  have uy : ∑ i ∈ G.Y, (G.N i s ^ 2 - G.N i s) ≤ 2 * 225 := by
    refine (sum_le_sum by').trans ?_
    unfold crossD at hd
    rw [G.extD] at hd
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ysum, hd, const_sum, G.sizes]
    omega
  rw [← G.splitXY] at lower
  omega

theorem three (h : G.h = 3) : False := by
  obtain ⟨a,b,c,ab,ac,bc,hx⟩ := card_eq_three.mp (show G.X.card = 3 by unfold BookGraph37.h at h; omega)
  have ta := C.tx3 h (show a ∈ G.X by simp [hx])
  have tb := C.tx3 h (show b ∈ G.X by simp [hx])
  have tc := C.tx3 h (show c ∈ G.X by simp [hx])
  simp [N, hx, ab, ac, bc, G.loopless, G.symm b a, G.symm c a, G.symm c b] at ta tb tc
  have ea := G.zero_one a b
  have eb := G.zero_one a c
  have ec := G.zero_one b c
  by_cases small : G.z a + G.z b + G.z c ≤ 4
  · apply C.empty3 h
    intro i hi
    simp [hx] at hi
    rcases hi with rfl|rfl|rfl <;> omega
  have hy := C.nonempty3 h (by simp [hx, ab, ac, bc]; omega)
  have hd := C.moments h
  have y0 (i : V) (hi : i ∈ G.Y) : G.z i * (G.z i - 1) = 0 := by
    rcases hy i hi with a|a <;> rw [a] <;> decide
  rw [sum_eq_zero y0] at hd
  simp [hx, ab, ac, bc] at hd
  have nn := G.cross0
  have cases : (G.z a = 3 ∧ G.z b = 3 ∧ G.z c = 3) ∨
      (G.z a = 2 ∧ G.z b = 2 ∧ G.z c = 3) ∨
      (G.z a = 2 ∧ G.z b = 3 ∧ G.z c = 2) ∨
      (G.z a = 3 ∧ G.z b = 2 ∧ G.z c = 2) := by
    have sqle (x : ℤ) (e : 1 ≤ x ∧ x ≤ 3) : x ^ 2 ≤ 4*x - 3 := by nlinarith [e.1,e.2]
    have := sqle (G.z a) (by omega)
    have := sqle (G.z b) (by omega)
    have := sqle (G.z c) (by omega)
    omega
  rcases cases with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> rw [u,v,w] at hd
  · refine C.triangle h ?_ hy (by linarith)
    intro i hi; simp [hx] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  · exact path3 a b c ab ac bc hx (by omega) (by omega) u v w (by linarith)
  · exact path3 a c b ac ab bc.symm (by rw [hx, Finset.pair_comm b c])
      (by omega) (by omega) u w v (by linarith)
  · exact path3 b c a bc ab.symm ac.symm (by rw [hx, Finset.insert_comm a b, Finset.pair_comm a c])
      (by omega) (by rw [G.symm]; omega) v w u (by linarith)

end Classes

end IdentitiesCore.BookGraph37
