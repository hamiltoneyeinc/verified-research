import Triple

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


def P (v : V) := G.Y.filter fun j => G.A v j = 1
def B (v : V) := G.Y.filter fun j => G.A v j ≠ 1
lemma py {v j : V} (hj : j ∈ G.P v) : j ∈ G.Y := (mem_filter.mp hj).1
lemma pa {v j : V} (hj : j ∈ G.P v) : G.A v j = 1 := (mem_filter.mp hj).2
lemma bymem {v j : V} (hj : j ∈ G.B v) : j ∈ G.Y := (mem_filter.mp hj).1
lemma ba {v j : V} (hj : j ∈ G.B v) : G.A v j = 0 :=
  (G.zero_one v j).resolve_right (mem_filter.mp hj).2
lemma pb {v j : V} (hj : j ∈ G.Y) : j ∈ G.P v ∨ j ∈ G.B v := by
  simp [P, B, hj, or_not]

lemma AE_sum (s : Finset V) (i : V) :
    ∑ j ∈ s, G.AE i j = ∑ k, G.A i k * G.D k s := by
  unfold AE D
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [G.es j k]

lemma EA_sum (s : Finset V) (i : V) :
    ∑ j ∈ s, G.AE j i = ∑ k, G.E i k * G.N k s := by
  unfold AE N
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [G.symm j k, mul_comm]

structure One (G : BookGraph37) (v : V) : Prop extends Classes G where
  onlyX : G.X = {v}

namespace One
variable {G : BookGraph37} {v : V} (H : One G v)
include H

lemma split (f : V → ℤ) :
    ∑ i, f i = f v + ∑ i ∈ G.P v, f i + ∑ i ∈ G.B v, f i := by
  rw [← G.splitXY, H.onlyX, sum_singleton, add_assoc, P, B,
    sum_filter_add_sum_filter_not G.Y (fun j => G.A v j = 1)]

lemma vx : v ∈ G.X := by simp [H.onlyX]
lemma h1 : G.h = 1 := by simp [h, H.onlyX]
lemma dv : G.deg v = 16 := G.degX H.vx
lemma wv : G.w v = 4 := by
  have ht := H.toClasses.tx H.vx
  simp [N, H.onlyX, G.loopless, H.h1] at ht
  rw [G.wx H.vx]; omega

lemma sumA1 (i : V) : G.deg i = G.A v i + G.N i (G.P v) + G.N i (G.B v) := by
  rw [G.symm v i]; exact H.split (G.A i)
lemma sumE1 (i : V) : G.w i = G.E v i + G.D i (G.P v) + G.D i (G.B v) := by
  rw [G.es v i]; exact H.split (G.E i)

lemma p_sum (f : V → ℤ) : ∑ j, G.A v j * f j = ∑ j ∈ G.P v, f j := by
  rw [H.split, G.loopless, zero_mul, zero_add]
  have p (j : V) (hj : j ∈ G.P v) : G.A v j * f j = f j := by rw [G.pa hj, one_mul]
  have b (j : V) (hj : j ∈ G.B v) : G.A v j * f j = 0 := by rw [G.ba hj, zero_mul]
  rw [sum_congr rfl p, sum_eq_zero b, add_zero]

lemma pc : ((G.P v).card : ℤ) = 16 := by simpa [← H.dv, deg] using (H.p_sum (fun _ => 1)).symm
lemma bc : ((G.B v).card : ℤ) = 20 := by
  have he := H.split (fun _ => 1)
  simp [H.pc] at he
  omega

lemma vp : G.D v (G.P v) = G.AE v v := (H.p_sum (G.E v)).symm
lemma vb : G.D v (G.B v) = 4 - G.AE v v := by
  have := H.sumE1 v
  rw [G.ed, H.vp, H.wv] at this; omega

omit H in
lemma va : G.N v (G.B v) = 0 := sum_eq_zero fun _ hj => G.ba hj

lemma sy (i : V) : G.S i = -G.A v i := by
  rw [H.toClasses.sX]; simp [N, H.onlyX, G.symm i v]
lemma wy {i : V} (hi : i ∈ G.Y) : G.w i = 2 * G.A v i + 2 := by
  have hc := G.compass_row i
  rw [H.toClasses.TH, H.h1, H.toClasses.xY hi, H.sy] at hc
  linarith

lemma commY {i j : V} (hi : i ∈ G.Y) (hj : j ∈ G.Y) :
    G.AE i j - G.AE j i = G.A v j - G.A v i := by
  rw [G.commutator_eq, H.toClasses.xY hi, H.toClasses.xY hj, H.sy, H.sy]; ring

lemma pairY {i : V} (hi : i ∈ G.Y) :
    G.N i (G.P v) = 9 - 4 * G.A v i - G.E v i := by
  have ne : v ≠ i := by rintro rfl; exact mem_compl.mp hi H.vx
  have ha : G.A2 v i = G.N i (G.P v) := by
    unfold A2; rw [H.p_sum (fun k => G.A k i)]
    exact sum_congr rfl fun j _ => G.symm j i
  rw [← ha, G.A2_eq, G.xX H.vx, H.toClasses.xY hi, if_neg ne]; ring

lemma nb {i : V} (hi : i ∈ G.Y) :
    G.N i (G.B v) = 8 + 3 * G.A v i + G.E v i := by
  linarith [H.pairY hi, H.sumA1 i, H.toClasses.degY hi]

lemma commV {i : V} (hi : i ∈ G.Y) :
    G.D i (G.P v) = G.AE i v + 4 * G.A v i - 2 + G.E v i := by
  have ne : v ≠ i := by rintro rfl; exact mem_compl.mp hi H.vx
  have hc := G.commutator_eq v i
  rw [G.A2_eq, if_neg ne, G.xX H.vx, H.toClasses.xY hi, H.sy, H.sy, G.loopless] at hc
  have ha : G.AE v i = G.D i (G.P v) := H.p_sum (G.E i)
  linarith

lemma unit (i : V) : G.E v i = 0 ∨ G.E v i = 1 := by
  rcases G.xy i with hi|hi
  · rw [H.onlyX, mem_singleton] at hi; subst i; exact Or.inl (G.ed _)
  have he := G.E_nonneg v i
  have hw := H.wy hi
  rcases G.pb (v := v) hi with hp|hb
  · have := H.commV hi
    have := G.ae0 i v
    have := G.d0 i (G.B v)
    have := H.sumE1 i
    have := G.pa hp
    omega
  · have hle (j : V) : G.A i j * G.E i j + (if v = j then G.E v i else 0) ≤ G.E i j := by
      by_cases hj : v = j
      · subst j; rw [G.symm i v, G.ba hb, G.es i v]; simp
      rcases G.zero_one i j with a|a <;> simp [hj, a, G.E_nonneg]
    have hs := sum_le_sum (s := univ) (fun j _ => hle j)
    rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)] at hs
    change G.AE i i + G.E v i ≤ G.w i at hs
    have := G.redPos i (by rw [H.toClasses.xY hi]; decide)
    have := G.ba hb
    omega

lemma cross : ∑ i ∈ G.B v, G.D i (G.P v) = 2 * G.AE v v := by
  have he (k : V) : G.E v k * G.N k (G.B v) = 9 * G.E v k + 3 * (G.A v k * G.E v k) := by
    rcases G.xy k with hk|hk
    · rw [H.onlyX, mem_singleton] at hk; subst k; simp [G.ed]
    rw [H.nb hk]; rcases H.unit k with e|e <;> rw [e] <;> ring
  have ht : ∑ i ∈ G.B v, G.AE i v = 9 * G.w v + 3 * G.AE v v := by
    rw [G.EA_sum]; simp only [he, sum_add_distrib, ← mul_sum]; rfl
  have p (i : V) (hi : i ∈ G.B v) :
      G.D i (G.P v) = G.AE i v - 2 + G.E v i := by
    rw [H.commV (G.bymem hi), G.ba hi]; ring
  rw [sum_congr rfl p, sum_add_distrib, sum_sub_distrib, const_sum, H.bc, ht, H.wv]
  change _ + G.D v (G.B v) = _
  rw [H.vb]; ring

end One

def L (v i : V) (t : Finset V) := ∑ k ∈ t, G.A i k * G.D k (G.B v)
def F (v i : V) (t : Finset V) := ∑ k ∈ t, G.E i k * G.N k (G.B v)

lemma L0 (v i : V) (t : Finset V) : 0 ≤ G.L v i t :=
  sum_nonneg fun k _ => mul_nonneg (G.a0 i k) (G.d0 k _)

namespace One
variable {G : BookGraph37} {v : V} (H : One G v)
include H

lemma summed {i : V} (hi : i ∈ G.Y) :
    G.A v i * G.D v (G.B v) + G.L v i (G.P v) + G.L v i (G.B v) + 20 * G.A v i =
      G.F v i (G.P v) + G.F v i (G.B v) := by
  have hc (j : V) (hj : j ∈ G.B v) : G.AE i j - G.AE j i = -G.A v i := by
    rw [H.commY hi (G.bymem hj), G.ba hj, zero_sub]
  have hs := sum_congr rfl hc
  rw [sum_sub_distrib, G.AE_sum, G.EA_sum, const_sum, H.bc, H.split,
    H.split (fun k => G.E i k * G.N k (G.B v)), va, mul_zero, zero_add, G.symm i v] at hs
  unfold L F; linarith

lemma fP (i : V) (k : V) (hk : k ∈ G.P v) :
    G.E i k * G.N k (G.B v) ≤ 12 * G.E i k := by
  rw [mul_comm 12]
  apply mul_le_mul_of_nonneg_left _ (G.E_nonneg i k)
  rw [H.nb (G.py hk), G.pa hk]
  have := H.unit k; omega

lemma fLe (i : V) :
    G.F v i (G.P v) ≤ 12 * G.D i (G.P v) ∧ G.F v i (G.B v) ≤ 9 * G.D i (G.B v) := by
  unfold F D
  rw [mul_sum, mul_sum]
  refine ⟨sum_le_sum (H.fP i), sum_le_sum ?_⟩
  intro k hk
  rw [mul_comm 9]
  apply mul_le_mul_of_nonneg_left _ (G.E_nonneg i k)
  rw [H.nb (G.bymem hk), G.ba hk]
  have := H.unit k; omega

lemma lBound (i : V) (k : V) (hk : k ∈ G.B v) :
    2 * G.A i k - G.A i k * G.E v k - G.D k (G.P v) ≤ G.A i k * G.D k (G.B v) := by
  have := H.sumE1 k
  have := H.wy (G.bymem hk)
  have := G.ba hk
  have := G.d0 k (G.P v)
  rcases G.zero_one i k with a|a <;> rw [a] <;> omega

lemma lLe (i : V) :
    2 * G.N i (G.B v) - G.AE i v - 2 * G.AE v v ≤ G.L v i (G.B v) := by
  have hs := sum_le_sum (H.lBound i)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, H.cross] at hs
  have he : ∑ k ∈ G.B v, G.A i k * G.E v k ≤ G.AE i v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => mul_nonneg (G.a0 i k) (G.E_nonneg v k))
  unfold L N; linarith

lemma rPos : 0 < G.AE v v := by
  by_contra! h
  have r : G.AE v v = 0 := by have := G.ae0 v v; omega
  have hv := H.vb
  obtain ⟨s,hs,ne⟩ := exists_ne_zero_of_sum_ne_zero (show G.D v (G.B v) ≠ 0 by omega)
  have es : G.E v s = 1 := (H.unit s).resolve_left ne
  have hy := G.bymem hs
  have a := G.ba hs
  have hp := row0 (f := fun i => G.D i (G.P v)) (fun k _ => G.d0 k _)
    (show ∑ i ∈ G.B v, G.D i (G.P v) = 0 by rw [H.cross, r]; decide) hs
  have hc := H.summed hy
  rw [a, zero_mul] at hc
  have := H.nb hy
  have := H.commV hy
  have := H.sumE1 s
  have := H.wy hy
  have := H.lLe s
  have := G.L0 v s (G.P v)
  have := H.fLe s
  omega

lemma marked {s : V} (hs : s ∈ G.P v) (es : G.E v s = 1) :
    G.D s (G.P v) = 3 ∧ G.AE s v = 0 ∧ G.D s (G.B v) = 0 := by
  have := H.commV (G.py hs)
  have := H.sumE1 s
  have := H.wy (G.py hs)
  have := G.pa hs
  have := G.ae0 s v
  have := G.d0 s (G.B v)
  omega

lemma equality {s : V} (hs : s ∈ G.P v) (es : G.E v s = 1) :
    G.AE v v = 4 ∧ G.F v s (G.P v) = 36 ∧ G.L v s (G.P v) = 0 ∧
    G.L v s (G.B v) = 16 := by
  have hy := G.py hs
  have a := G.pa hs
  have hc := H.summed hy
  rw [a, one_mul] at hc
  have := H.marked hs es
  have := H.nb hy
  have := H.vb
  have := G.d0 v (G.B v)
  have := H.lLe s
  have := G.L0 v s (G.P v)
  have := H.fLe s
  omega

lemma touches {s q : V} (hs : s ∈ G.P v) (es : G.E v s = 1)
    (hq : q ∈ G.B v) (pos : G.D q (G.P v) ≠ 0) : G.A s q = 1 := by
  obtain ⟨r,_,_,lb⟩ := H.equality hs es
  have hb : ∑ k ∈ G.B v, G.A s k * G.D k (G.B v) ≤
      ∑ k ∈ G.B v, (2 * G.A s k - G.A s k * G.E v k - G.D k (G.P v)) := by
    have hz (k : V) (_ : k ∈ G.B v) : G.A s k * G.E v k = 0 :=
      zero_row (f := fun j => G.A s j * G.E v j)
        (fun j => mul_nonneg (G.a0 s j) (G.E_nonneg v j)) (H.marked hs es).2.1 k
    rw [sum_sub_distrib, sum_sub_distrib, sum_eq_zero hz, ← mul_sum, H.cross]
    change G.L v s (G.B v) ≤ 2 * G.N s (G.B v) - 0 - 2 * G.AE v v
    rw [H.nb (G.py hs), G.pa hs]; omega
  have e := eqrow (H.lBound s) hb hq
  rcases G.zero_one s q with a|a
  · rw [a] at e; omega
  · exact a

lemma supported {s k : V} (hs : s ∈ G.P v) (es : G.E v s = 1)
    (hk : k ∈ G.P v) (pos : G.E s k ≠ 0) : G.E v k = 1 := by
  have he : ∑ j ∈ G.P v, 12 * G.E s j ≤ ∑ j ∈ G.P v, G.E s j * G.N j (G.B v) := by
    rw [← mul_sum]
    change 12 * G.D s (G.P v) ≤ G.F v s (G.P v)
    rw [(H.marked hs es).1, (H.equality hs es).2.1]; decide
  have eq := eqrow (H.fP s) he hk
  rw [H.nb (G.py hk), G.pa hk] at eq
  rcases H.unit k with e|e
  · rw [e] at eq; omega
  · exact e

end One

namespace One
variable {G : BookGraph37} {v : V} (H : One G v)
include H

theorem impossible : False := by
  obtain ⟨s,hs,ns⟩ := exists_ne_zero_of_sum_ne_zero
    (show G.D v (G.P v) ≠ 0 by rw [H.vp]; exact H.rPos.ne')
  have es := (H.unit s).resolve_left ns
  obtain ⟨r,_,lp,_⟩ := H.equality hs es
  obtain ⟨q,hq,nq⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i ∈ G.B v, G.D i (G.P v)) ≠ 0 by rw [H.cross, r]; decide)
  have noB (k : V) (hk : k ∈ G.B v) : G.E v k = 0 :=
    row0 (f := G.E v) (fun j _ => G.E_nonneg v j) (by change G.D v (G.B v) = 0; rw [H.vb,r]; decide) hk
  have qv : G.AE q v = 4 := by
    have pt (k : V) : G.A q k * G.E v k = G.E v k := by
      rcases G.xy k with hk|hk
      · rw [H.onlyX, mem_singleton] at hk; subst k; simp [G.ed]
      rcases G.pb (v := v) hk with hp|hb
      · rcases H.unit k with e|e
        · simp [e]
        rw [G.symm, H.touches hp e hq nq, one_mul]
      · simp [noB k hb]
    unfold AE; simp_rw [pt]; exact H.wv
  have qb : G.D q (G.B v) = 0 := by
    have := H.sumE1 q
    have := H.wy (G.bymem hq)
    have := H.commV (G.bymem hq)
    have := G.ba hq
    have := noB q hq
    omega
  have sq : G.AE s q = 0 := by
    apply sum_eq_zero
    intro k _
    rcases G.xy k with hk|hk
    · rw [H.onlyX, mem_singleton] at hk; subst k; rw [G.es, noB q hq, mul_zero]
    rcases G.pb (v := v) hk with hp|hb
    · have he := row0 (f := fun j => G.A s j * G.D j (G.B v))
        (fun j _ => mul_nonneg (G.a0 s j) (G.d0 j _)) lp hp
      rw [G.es q k]
      rcases mul_eq_zero.mp he with a|d
      · rw [a,zero_mul]
      · rw [row0 (f := G.E k) (fun j _ => G.E_nonneg k j) d hq, mul_zero]
    · rw [row0 (f := G.E q) (fun j _ => G.E_nonneg q j) qb hb, mul_zero]
  have qs : G.AE q s = 3 := by
    have p (k : V) (hk : k ∈ G.P v) : G.A q k * G.E s k = G.E s k := by
      by_cases e : G.E s k = 0
      · simp [e]
      rw [G.symm, H.touches hk (H.supported hs es hk e) hq nq, one_mul]
    have b (k : V) (hk : k ∈ G.B v) : G.A q k * G.E s k = 0 := by
      rw [row0 (f := G.E s) (fun j _ => G.E_nonneg s j) (H.marked hs es).2.2 hk, mul_zero]
    unfold AE
    rw [H.split, G.symm q v, G.ba hq, zero_mul, zero_add, sum_congr rfl p, sum_eq_zero b, add_zero]
    exact (H.marked hs es).1
  have := H.commY (G.py hs) (G.bymem hq)
  have := G.pa hs
  have := G.ba hq
  omega

end One

end IdentitiesCore.BookGraph37
