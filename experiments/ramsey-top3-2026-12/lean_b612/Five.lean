import Triple
import DegreeBounds

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


lemma red_count {i j : V} (a : G.A i j = 1) : G.A2 i j = 5 - G.E i j := by
  have ne : i ≠ j := by rintro rfl; simp [G.loopless] at a
  rw [G.A2_eq, if_neg ne, a]; ring

lemma swapAE (v : V) :
    ∑ j ∈ G.Y, G.A v j * G.AE j v =
      ∑ k, G.E v k * (∑ j ∈ G.Y, G.A v j * G.A j k) := by
  simp only [AE, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

namespace Classes
variable {G : BookGraph37} (C : Classes G)
include C

lemma fiveProfile (h : G.h = 5) : ∃ v ∈ G.X, G.z v = 4 ∧ G.D v G.X = 0 ∧
    ∀ j ∈ G.X, G.z j = 3 + (if v = j then 1 else 0) := by
  have zy := C.zeroY h.ge
  have hx : ∑ i ∈ G.X, G.z i = 16 := by
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.m := G.splitXY G.z
    rw [sum_eq_zero zy] at hs
    have := C.mass; omega
  have nx (i : V) (hi : i ∈ G.X) : G.N i G.X = G.z i := by have := C.tx hi; omega
  have upper (i : V) (hi : i ∈ G.X) : G.z i ≤ 4 := by
    have ht : G.N i G.X < G.h := G.nLt i hi
    have := nx i hi; omega
  obtain ⟨v,hv,zv⟩ : ∃ v ∈ G.X, G.z v = 4 := by
    by_contra! hn
    have h3 (i : V) (hi : i ∈ G.X) : G.z i ≤ 3 := by
      have := upper i hi; have := hn i hi; omega
    have := sum_le_sum h3
    rw [hx, const_sum] at this
    unfold BookGraph37.h at h; omega
  have full (j : V) (hj : j ∈ G.X) :
      G.A v j + (if v = j then 1 else 0) = 1 := by
    have le (k : V) (_ : k ∈ G.X) : G.A v k + (if v = k then 1 else 0) ≤ 1 := by
      by_cases e : v = k
      · subst k; simp [G.loopless]
      rcases G.zero_one v k with a|a <;> simp [e, a]
    apply eqrow le _ hj
    rw [sum_add_distrib, sum_ite_eq, if_pos hv, const_sum]
    change G.h * 1 ≤ G.N v G.X + 1
    rw [nx v hv]; omega
  have hv0 : G.D v G.X = 0 := by
    have pt (j : V) : G.A v j * G.z j + (if v = j then G.z v else 0) = G.z j := by
      by_cases he : v = j
      · subst j; simp [G.loopless]
      rcases G.xy j with hj|hj
      · have := full j hj; rw [if_neg he] at this; simp [he, show G.A v j = 1 by omega]
      · simp [he, zy j hj]
    have hs := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
    rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)] at hs
    change G.Z v + G.z v = G.m at hs
    have := C.zx hv; omega
  refine ⟨v,hv,zv,hv0,?_⟩
  have le (i : V) (hi : i ∈ G.X) : G.z i ≤ 3 + (if v = i then 1 else 0) := by
    by_cases ne : v = i
    · subst i; simp [zv]
    rw [if_neg ne]
    by_contra! bad
    have zi : G.z i = 4 := by have := upper i hi; omega
    have a : G.A v i = 1 := by have := full i hi; rw [if_neg ne] at this; omega
    have e : G.E v i = 0 := by have := G.dLe v hi; have := G.E_nonneg v i; omega
    have off (j : V) (hj : j ∈ G.Y) : G.A v j * G.A j i = 0 := by
      have leZ : G.A j v * G.z v + G.A j i * G.z i ≤ G.Z j :=
        pair_bound (f := fun k => G.A j k * G.z k) (fun k => mul_nonneg (G.a0 j k) (C.z0 k)) ne
      have := C.zy hj
      have := G.d0 j G.X
      have := zy j hj
      rw [zv, zi, G.symm j v] at leZ
      rcases G.zero_one v j with a|a <;> rcases G.zero_one j i with b|b <;> rw [a,b] <;> omega
    have b := G.red_count a
    unfold A2 at b
    rw [← G.splitXY, sum_eq_zero off, e] at b
    have leA : (∑ j ∈ G.X, G.A v j * G.A j i) ≤ G.N v G.X :=
      sum_le_sum fun j _ => mul_le_of_le_one_right (G.a0 v j)
        (by rcases G.zero_one j i with u|u <;> omega)
    rw [nx v hv] at leA; omega
  intro j hj
  apply eqrow le _ hj
  rw [sum_add_distrib, sum_ite_eq, if_pos hv, const_sum, hx]
  unfold BookGraph37.h at h; omega

theorem five (h : G.h = 5) : False := by
  obtain ⟨v,hv,zv,hv0,profile⟩ := C.fiveProfile h
  have nv : G.N v G.X = 4 := by have := C.tx hv; omega
  have wv : G.w v = 8 := by rw [G.wx hv, zv]; decide
  have zy := C.zeroY h.ge
  have ty (i : V) (hi : i ∈ G.Y) : G.N i G.X = 2 := by
    have := C.ty hi; have := zy i hi; omega
  have dy (i : V) (hi : i ∈ G.Y) : G.D i G.X = 1 - G.A v i := by
    have e (k : V) (hk : k ∈ G.X) : G.A i k * G.z k =
        3 * G.A i k + (if v = k then G.A v i else 0) := by
      rw [profile k hk]
      by_cases he : v = k
      · subst k; rw [G.symm i v]; simp; ring
      · simp [he]; ring
    have ze : G.Z i = 3 * G.N i G.X + G.A v i := by
      unfold Z N
      rw [← G.splitXY, sum_congr rfl e, sum_add_distrib, sum_ite_eq, if_pos hv, ← mul_sum,
        sum_eq_zero (s := G.Y) (fun j hj => by rw [zy j hj, mul_zero]), add_zero]
    linarith [C.zy hi, zy i hi, ty i hi]
  have ev (i : V) (hi : i ∈ G.Y) : G.E v i ≤ 1 - G.A v i := by
    rw [G.es, ← dy i hi]; exact G.dLe i hv
  have cap (i : V) (hi : i ∈ G.Y) : G.A v i * G.AE i v ≤ 3 * G.A v i := by
    rcases G.zero_one v i with a|a
    · simp [a]
    have he : G.E v i = 0 := by have := ev i hi; have := G.E_nonneg v i; omega
    have hc := G.commutator_eq v i
    rw [G.red_count a, he, a, G.xX hv, C.xY hi, C.sX, C.sX, nv, ty i hi] at hc
    have := G.ae_le v i
    have := G.E_nonneg i v
    have := C.wy hi
    have := zy i hi
    rw [a]; omega
  have need (k : V) : 6 * G.E v k ≤ G.E v k * ∑ j ∈ G.Y, G.A v j * G.A j k := by
    by_cases he : G.E v k = 0
    · simp [he]
    have hk : k ∈ G.Y := (G.xy k).resolve_left (fun hx => by
      have := G.dLe v hx; have := G.E_nonneg v k; omega)
    have := ev k hk
    have := G.E_nonneg v k
    have := G.a0 v k
    have a : G.A v k = 0 := by omega
    have ne : v ≠ k := by rintro rfl; exact he (G.ed _)
    have b := G.A2_eq v k
    rw [G.xX hv, C.xY hk, a, if_neg ne] at b
    unfold A2 at b
    rw [← G.splitXY] at b
    have le : ∑ j ∈ G.X, G.A v j * G.A j k ≤ G.N k G.X := by
      apply sum_le_sum
      intro j _
      rw [G.symm j k]
      exact mul_le_of_le_one_left (G.a0 k j) (by rcases G.zero_one v j with u|u <;> omega)
    rw [mul_comm 6]
    exact mul_le_mul_of_nonneg_left (by have := ty k hk; omega) (G.E_nonneg v k)
  have hc := sum_le_sum cap
  rw [G.swapAE, ← mul_sum] at hc
  have hs := (sum_le_sum (s := univ) (fun k _ => need k)).trans hc
  rw [← mul_sum] at hs
  change 6 * G.w v ≤ 3 * G.N v G.Y at hs
  have := G.sumA v
  have := G.degX hv
  omega

end Classes

end IdentitiesCore.BookGraph37
