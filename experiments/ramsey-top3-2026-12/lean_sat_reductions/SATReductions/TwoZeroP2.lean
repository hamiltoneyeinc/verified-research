import SATReductions.BreakthroughsBridge
import SATReductions.Moments

noncomputable section
open Finset
open scoped Classical
namespace SATReductions

variable {G : Fin 34 → Fin 34 → Prop} {u : Fin 34}

namespace TwoZeroP2

def perm : Fin 8 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,2,3], ![0,1,3,2], ![1,0,3,2],
    ![2,3,0,1], ![3,2,0,1], ![2,3,1,0], ![3,2,1,0]]

-- Manifest order, with the sixteen entries in binary order 0000 through 1111.
def counts : Fin 20 → Fin 16 → ℤ :=
  ![
    ![0,1,1,0,1,4,4,0,1,4,4,0,0,0,0,1],
    ![1,0,1,0,0,5,4,0,1,4,3,1,0,0,1,0],
    ![0,1,1,0,1,4,4,0,1,4,3,1,0,0,1,0],
    ![0,0,2,0,1,5,3,0,1,4,3,1,0,0,1,0],
    ![0,0,2,0,0,5,4,0,2,4,2,1,0,0,1,0],
    ![1,0,1,0,0,5,4,0,0,5,4,0,0,0,1,0],
    ![1,0,0,1,1,4,4,0,0,5,4,0,0,0,1,0],
    ![0,1,1,0,1,4,4,0,0,5,4,0,0,0,1,0],
    ![0,1,0,1,2,3,4,0,0,5,4,0,0,0,1,0],
    ![0,0,2,0,1,5,3,0,0,5,4,0,0,0,1,0],
    ![0,0,1,1,2,4,3,0,0,5,4,0,0,0,1,0],
    ![0,1,0,1,1,4,4,0,1,4,4,0,0,0,1,0],
    ![0,0,1,1,1,5,3,0,1,4,4,0,0,0,1,0],
    ![0,2,0,0,0,4,5,0,0,4,5,0,1,0,0,0],
    ![1,0,0,1,0,5,4,0,0,4,5,0,1,0,0,0],
    ![0,1,1,0,0,5,4,0,0,4,5,0,1,0,0,0],
    ![0,1,0,1,1,4,4,0,0,4,5,0,1,0,0,0],
    ![0,0,1,1,1,5,3,0,0,4,5,0,1,0,0,0],
    ![1,0,0,0,0,5,5,0,0,5,5,0,0,0,0,0],
    ![0,1,0,0,1,4,5,0,0,5,5,0,0,0,0,0]]

def code (p : Fin 4 → Bool) : Fin 16 :=
  ⟨8*(p 0).toNat + 4*(p 1).toNat + 2*(p 2).toNat + (p 3).toNat, by
    cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> decide⟩

def histogram (n : Fin 20) (p : Fin 4 → Bool) := counts n (code p)

-- a,b,c,d are the four cross-overlap deficits in order 02,03,12,13.
-- r,s are the two pure edge rows, i,j,k,l the triples, q the full row.
private def recover (a b c d r s i j k l q : ℤ) : Fin 16 → ℤ :=
  ![1+r+s-a-b-c-d-q, b+d-s+j+q, a+c-s+i+q, s,
    c+d-r+l+q, 5-d-j-l-q, 5-c-i-l-q, l,
    a+b-r+k+q, 5-b-j-k-q, 5-a-i-k-q, k, r, j, i, q]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem enumerate :
    ∀ a b c d : Fin 4, a.val + b.val + c.val + d.val ≤ 3 →
    ∀ r i j q : Bool, r.toNat + i.toNat + j.toNat + q.toNat ≤ 1 →
    ∀ s k l : Bool, s.toNat + k.toNat + l.toNat + q.toNat ≤ 1 →
    let h := recover a.val b.val c.val d.val r.toInt s.toInt i.toInt j.toInt k.toInt l.toInt q.toInt
    0 ≤ h 0 → 0 ≤ h 1 → 0 ≤ h 2 → 0 ≤ h 4 → 0 ≤ h 8 →
    ∃ z n, ∀ p, h (code p) = histogram n (p ∘ perm z) := by
  dsimp only
  decide +kernel

private def laws (m : Fin 16 → ℤ) (total x y z w xy zw xz xw yz yw : ℤ) : Prop :=
  m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 +
    m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14 + m 15 = total ∧
  m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14 + m 15 = x ∧
  m 4 + m 5 + m 6 + m 7 + m 12 + m 13 + m 14 + m 15 = y ∧
  m 2 + m 3 + m 6 + m 7 + m 10 + m 11 + m 14 + m 15 = z ∧
  m 1 + m 3 + m 5 + m 7 + m 9 + m 11 + m 13 + m 15 = w ∧
  m 12 + m 13 + m 14 + m 15 = xy ∧ m 3 + m 7 + m 11 + m 15 = zw ∧
  m 10 + m 11 + m 14 + m 15 = xz ∧ m 9 + m 11 + m 13 + m 15 = xw ∧
  m 6 + m 7 + m 14 + m 15 = yz ∧ m 5 + m 7 + m 13 + m 15 = yw

private def tally (p : Fin 4 → Bool) (i : Fin 16) : ℤ := if code p = i then 1 else 0

private theorem row : ∀ p : Fin 4 → Bool,
    let f := fun i => (p i).toInt
    laws (tally p) 1 (f 0) (f 1) (f 2) (f 3) (f 0 * f 1) (f 2 * f 3)
      (f 0 * f 2) (f 0 * f 3) (f 1 * f 2) (f 1 * f 3) := by
  unfold laws
  decide

private def mult (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (v : Fin 4 → Fin 34)
    (i : Fin 16) := ∑ x ∈ B G u, tally (incidence G v x) i

variable {v : Fin 4 → Fin 34}

private theorem sums :
    laws (mult G u v) (B G u).card (ext G u (v 0)) (ext G u (v 1))
      (ext G u (v 2)) (ext G u (v 3)) (ov G u (v 0) (v 1)) (ov G u (v 2) (v 3))
      (ov G u (v 0) (v 2)) (ov G u (v 0) (v 3)) (ov G u (v 1) (v 2)) (ov G u (v 1) (v 3)) := by
  have e (x) := row (incidence G v x)
  have bit_eq (x i) : (incidence G v x i).toInt = A G (v i) x := by
    unfold incidence A
    split <;> rfl
  simp only [laws, bit_eq] at e
  have sz : ((B G u).card : ℤ) = ∑ _x ∈ B G u, (1 : ℤ) := by simp
  simp only [laws, mult, sz, ext, ov, localC, ← sum_add_distrib]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := e x
    assumption

private theorem asBool {x : ℤ} (lo : 0 ≤ x) (hi : x ≤ 1) : ∃ b : Bool, x = b.toInt := by
  rcases show x = 0 ∨ x = 1 by omega with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

set_option maxHeartbeats 1500000 in
private theorem classify {m : Fin 16 → ℤ} {xy zw xz xw yz yw : ℤ}
    (nn : ∀ i, 0 ≤ m i) (h : laws m 21 10 10 10 10 xy zw xz xw yz yw)
    (hxy : xy ≤ 1) (hzw : zw ≤ 1) (hxz : xz ≤ 5) (hxw : xw ≤ 5)
    (hyz : yz ≤ 5) (hyw : yw ≤ 5) :
    ∃ z n, ∀ p, m (code p) = histogram n (p ∘ perm z) := by
  unfold laws at h
  have eq : m = recover (5-xz) (5-xw) (5-yz) (5-yw)
      (m 12) (m 3) (m 14) (m 13) (m 11) (m 7) (m 15) := by
    funext j
    rcases (show ∀ j : Fin 16, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨
      j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 by decide) j with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [recover, Matrix.cons_val] <;> omega
  have := nn 0
  have := nn 3
  have := nn 7
  have := nn 11
  have := nn 12
  have := nn 13
  have := nn 14
  have := nn 15
  have small : (5-xz) + (5-xw) + (5-yz) + (5-yw) ≤ 3 := by omega
  have pack (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ 3) : ∃ a : Fin 4, x = (a.val : ℤ) :=
    ⟨⟨x.toNat,by omega⟩,by simp; omega⟩
  obtain ⟨a,ha⟩ := pack (5-xz) (by omega) (by omega)
  obtain ⟨b,hb⟩ := pack (5-xw) (by omega) (by omega)
  obtain ⟨c,hc⟩ := pack (5-yz) (by omega) (by omega)
  obtain ⟨d,hd⟩ := pack (5-yw) (by omega) (by omega)
  obtain ⟨r,hr⟩ := asBool (nn 12) (by omega)
  obtain ⟨s,hs⟩ := asBool (nn 3) (by omega)
  obtain ⟨i,hi⟩ := asBool (nn 14) (by omega)
  obtain ⟨j,hj⟩ := asBool (nn 13) (by omega)
  obtain ⟨k,hk⟩ := asBool (nn 11) (by omega)
  obtain ⟨l,hl⟩ := asBool (nn 7) (by omega)
  obtain ⟨q,hq⟩ := asBool (nn 15) (by omega)
  rw [ha,hb,hc,hd,hr,hs,hi,hj,hk,hl,hq] at eq
  have e (b : Bool) : b.toInt = (b.toNat : ℤ) := by cases b <;> rfl
  simp only [e] at hr hs hi hj hk hl hq
  have left : r.toNat + i.toNat + j.toNat + q.toNat ≤ 1 := by omega
  have right : s.toNat + k.toNat + l.toNat + q.toNat ≤ 1 := by omega
  rw [eq] at nn ⊢
  exact enumerate a b c d (by omega) r i j q left s k l right (nn 0) (nn 1) (nn 2) (nn 4) (nn 8)

theorem perm_bijective (z : Fin 8) : Function.Bijective (perm z) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun {i j} => (show ∀ z i j, perm z i = perm z j → i = j by decide) z i j,rfl⟩

theorem perm_preserves_blocks : ∀ z i j,
    (perm z i).val / 2 = (perm z j).val / 2 ↔ i.val / 2 = j.val / 2 := by decide

set_option maxHeartbeats 2000000 in
theorem perm_complete : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ i j, (f i).val / 2 = (f j).val / 2 ↔ i.val / 2 = j.val / 2) →
    ∃ z, f = perm z := by
  have all : ∀ f : Fin 4 → Fin 4, (∀ i j, f i = f j → i = j) →
      (∀ i j, (f i).val / 2 = (f j).val / 2 ↔ i.val / 2 = j.val / 2) →
      ∃ z, f = perm z := by decide +kernel
  exact fun f inj => all f (fun _ _ e => inj e)

-- Feasibility here concerns the four-column constraints alone.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem histogram_feasible : ∀ n,
    (∀ p, 0 ≤ histogram n p) ∧ (∑ p, histogram n p) = 21 ∧
    (∀ i, (∑ p, if p i then histogram n p else 0) = 10) ∧
    (∀ i j, i ≠ j → (∑ p, if p i && p j then histogram n p else 0) ≤
      if i.val / 2 = j.val / 2 then 1 else 5) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem distinct_orbits : ∀ i j z,
    (∀ p, histogram i p = histogram j (p ∘ perm z)) → i = j := by
  decide +kernel

private theorem orient (size : ((B G u).card : ℤ) = 21)
    (col : ∀ i, ext G u (v i) = 10)
    (xy : ov G u (v 0) (v 1) ≤ 1) (zw : ov G u (v 2) (v 3) ≤ 1)
    (xz : ov G u (v 0) (v 2) ≤ 5) (xw : ov G u (v 0) (v 3) ≤ 5)
    (yz : ov G u (v 1) (v 2) ≤ 5) (yw : ov G u (v 1) (v 3) ≤ 5) :
    ∃ z n, rowMult G u (v ∘ perm z) = histogram n := by
  have h := sums (G := G) (u := u) (v := v)
  simp only [size, col] at h
  have nn (i) : 0 ≤ mult G u v i := by
    unfold mult tally
    rw [sum_boole]
    exact Int.natCast_nonneg _
  obtain ⟨z,n,eq⟩ := classify nn h xy zw xz xw yz yw
  refine ⟨z,n,?_⟩
  have bij : Function.Bijective (fun p : Fin 4 → Bool => p ∘ perm z) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(perm_bijective z).2.injective_comp_right,rfl⟩
  have inj : Function.Injective code := fun {p q} =>
    (show ∀ p q, code p = code q → p = q by decide) p q
  funext t
  obtain ⟨p,rfl⟩ := bij.2 t
  rw [← eq]
  unfold rowMult mult tally
  rw [sum_boole]
  congr 2
  refine filter_congr fun x _ => ?_
  change (incidence G v x ∘ perm z = p ∘ perm z) ↔ _
  exact (bij.1.eq_iff (a := incidence G v x) (b := p)).trans inj.eq_iff.symm

end TwoZeroP2

open TwoZeroP2

theorem b315_d12_two_zero_p2_complete (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    {a b d e : Fin 34} (ha : G u a) (hb : G u b) (hd : G u d) (he : G u e)
    (ma : c G u a = 1) (mb : c G u b = 1) (md : c G u d = 1) (me : c G u e = 1)
    (ab : G a b) (de : G d e) (ad : BluePair G a d) (ae : BluePair G a e)
    (bd : BluePair G b d) (be : BluePair G b e)
    (da : deg G a = 12) (db : deg G b = 12) (dd : deg G d = 12) (ed : deg G e = 12) :
    let v := ![a,b,d,e]
    ((B G u).card : ℤ) = 21 ∧ (∀ i, ext G u (v i) = 10) ∧
    ov G u a b ≤ 1 ∧ ov G u d e ≤ 1 ∧ ov G u a d ≤ 5 ∧ ov G u a e ≤ 5 ∧
    ov G u b d ≤ 5 ∧ ov G u b e ≤ 5 ∧ ∃ z n, rowMult G u (v ∘ perm z) = histogram n := by
  have size : ((B G u).card : ℤ) = 21 := by rw [sizeB g,hr]; decide
  have col (i : Fin 4) : ext G u (![a,b,d,e] i) = 10 := by
    rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with rfl|rfl|rfl|rfl <;>
      simp only [Matrix.cons_val, extCount g ha, extCount g hb, extCount g hd,
        extCount g he, ma, mb, md, me, da, db, dd, ed] <;> decide
  have blue5 {x y} (hx : G u x) (hy : G u y) (dx : deg G x = 12)
      (dy : deg G y = 12) (p : BluePair G x y) : ov G u x y ≤ 5 := by
    have := ovBlue g hx hy p
    have := lcPos G (H G u) x y
    omega
  have h1 := ovRed g ha hb ab
  have h2 := ovRed g hd he de
  have h3 := blue5 ha hd da dd ad
  have h4 := blue5 ha he da ed ae
  have h5 := blue5 hb hd db dd bd
  have h6 := blue5 hb he db ed be
  exact ⟨size,col,h1,h2,h3,h4,h5,h6,orient size col h1 h2 h3 h4 h5 h6⟩

-- m_x counts the selected root's neighbours seen by an outside vertex x.
theorem p2_overlap_lower (g : BookFree 34 3 15 G) (u : Fin 34) :
    ∑ x ∈ B G u, (10 * count G (H G u) x - 30) ≤
      ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, ov G u i j := by
  have sq : ∑ x ∈ B G u, count G (H G u) x ^ 2 =
      ∑ i ∈ H G u, ∑ j ∈ H G u, ov G u i j := by
    unfold count ov localC
    conv_rhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm (s := H G u)]
    refine sum_congr rfl fun x _ => ?_
    simp only [← mul_sum, ← sum_mul, pow_two]
    rw [show ∑ i ∈ H G u, A G x i = ∑ i ∈ H G u, A G i x from
      sum_congr rfl fun i _ => flipA g x i]
  have diag' (i) : ov G u i i = count G (B G u) i := by
    simp only [ov,localC,sqbit,count]
  have e : ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, ov G u i j =
      ∑ x ∈ B G u, (count G (H G u) x ^ 2 - count G (H G u) x) := by
    rw [sum_sub_distrib, sq, swapCount g (B G u), ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [sum_erase_eq_sub hi,diag']
  rw [e]
  exact sum_le_sum fun x _ => by nlinarith [convex (count G (H G u) x) 5]

namespace TwoZeroP2

-- Charge each blue pair's deficit to the first endpoint, doubling before
-- symmetrizing. At least ten other vertices in H are blue to each endpoint.
private def charge (G : Fin 34 → Fin 34 → Prop) (i j : Fin 34) :=
  5 - 4 * A G i j - 2 * t G 12 i * (1 - A G i j)

private theorem upper (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) (leaf : ∀ i ∈ H G u, c G u i ≤ 1) :
    ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, ov G u i j ≤
      660 - 4 * (∑ i ∈ H G u, c G u i) - 20 * S G 12 u := by
  have pair (i) (hi : i ∈ H G u) (j) (hj : j ∈ (H G u).erase i) :
      2 * ov G u i j ≤ charge G i j + charge G j i := by
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    unfold charge t
    rw [flipA g j i]
    by_cases h : G i j
    · have := ovRed g (memH.mp hi) (memH.mp hj) h
      rw [one h]
      omega
    · have := ovBlue g (memH.mp hi) (memH.mp hj) ⟨ji.symm,h⟩
      have := lcPos G (H G u) i j
      rw [zero h]
      omega
  have bound (i) (hi : i ∈ H G u) :
      ∑ j ∈ (H G u).erase i, charge G i j ≤ 55 - 4*c G u i - 20*t G 12 i := by
    rw [sum_erase_eq_sub hi]
    unfold charge
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sizeH, hr, common, zero (g.loop i)]
    nlinarith [mul_nonneg (tpos hm i) (sub_nonneg.mpr (leaf i hi))]
  have symm : ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, charge G j i =
      ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, charge G i j := by
    have e (f : Fin 34 → Fin 34 → ℤ) :
        ∑ i ∈ H G u, ∑ j ∈ (H G u).erase i, f i j =
          (∑ i ∈ H G u, ∑ j ∈ H G u, f i j) - ∑ i ∈ H G u, f i i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ hi => sum_erase_eq_sub hi
    rw [e (fun i j => charge G j i),e (charge G),sum_comm]
  have a := sum_le_sum fun i hi => sum_le_sum (pair i hi)
  simp only [← mul_sum, sum_add_distrib, symm] at a
  have b := sum_le_sum bound
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, sizeH, hr] at b
  unfold S
  omega

private theorem deficit (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) (leaf : ∀ i ∈ H G u, c G u i ≤ 1) :
    30 + 10 * S G 12 u ≤ 6 * ∑ i ∈ H G u, c G u i := by
  have h := (p2_overlap_lower g u).trans (upper g hr hm leaf)
  have f : ∑ x ∈ B G u, count G (H G u) x =
      ∑ i ∈ H G u, (11 - c G u i - t G 12 i) := by
    rw [swapCount g]
    refine sum_congr rfl fun i hi => ?_
    change ext G u i = _
    rw [extCount g (memH.mp hi),t]
    omega
  rw [sum_sub_distrib, ← mul_sum, f, sum_sub_distrib, sum_sub_distrib, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, sizeH, sizeB g, hr] at h
  unfold S at *
  omega

end TwoZeroP2

def table_d12_6P2 : List (ℕ × ℕ) := [(1,2),(3,4),(5,6),(7,8),(9,10),(11,12)]
def table_d12_5P2_2P1 : List (ℕ × ℕ) := [(1,2),(3,4),(5,6),(7,8),(9,10)]

namespace TwoZeroP2

-- The final pair of slots is either an edge or two isolated vertices.
private def table (six : Bool) := if six then table_d12_6P2 else table_d12_5P2_2P1
private abbrev active (six : Bool) (i : Fin 6) := i ≠ 5 ∨ six = true
private def block (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩
private def left (i : Fin 6) : Fin 12 := ⟨2*i.val, by omega⟩
private def right (i : Fin 6) : Fin 12 := ⟨2*i.val + 1, by omega⟩
private def mate : Fin 12 → Fin 12 := ![1,0,3,2,5,4,7,6,9,8,11,10]

private theorem table_spec : ∀ six (i j : Fin 12),
    TableEdge (table six) i j ↔ active six (block i) ∧ j = mate i := by
  unfold TableEdge active
  decide

private def Iso (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (six : Bool)
    (w : Fin 12 → Fin 34) :=
  Function.Injective w ∧ H G u = univ.image w ∧
  ∀ i j, G (w i) (w j) ↔ TableEdge (table six) i j

variable {six : Bool} {w : Fin 12 → Fin 34}

private theorem Iso.root (h : Iso G u six w) : deg G u = 12 := by
  rw [← sizeH, h.2.1, card_image_of_injective _ h.1, card_univ, Fintype.card_fin]
  rfl

private theorem Iso.localDegree (h : Iso G u six w) (i) :
    c G u (w i) = if active six (block i) then 1 else 0 := by
  rw [← common, h.2.1, sum_image h.1.injOn]
  simp only [A, h.2.2, table_spec]
  by_cases a : active six (block i) <;> simp [a]

private theorem Iso.bound (h : Iso G u six w) (g : BookFree 34 3 15 G)
    (hm : AtMost G 12) : S G 12 u ≤ if six then 4 else 3 := by
  have leaf (i) (hi : i ∈ H G u) : c G u i ≤ 1 := by
    rw [h.2.1] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [h.localDegree]
    split <;> decide
  have d := deficit g h.root hm leaf
  have total : ∑ i ∈ H G u, c G u i = if six then 12 else 10 := by
    rw [h.2.1, sum_image h.1.injOn]
    simp only [h.localDegree]
    unfold active
    cases six <;> decide
  rw [total] at d
  cases six <;> simp at d ⊢ <;> omega

end TwoZeroP2

theorem p2_six_deficit_le_4 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_6P2) : ∑ i ∈ H G u, (12 - deg G i) ≤ 4 := by
  obtain ⟨w,hw⟩ := r
  exact Iso.bound (six := true) (w := w) (u := u) hw g hm

theorem p2_five_p1_two_deficit_le_3 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_5P2_2P1) : ∑ i ∈ H G u, (12 - deg G i) ≤ 3 := by
  obtain ⟨w,hw⟩ := r
  exact Iso.bound (six := false) (w := w) (u := u) hw g hm

namespace TwoZeroP2

private theorem pairSum (f : Fin 12 → ℤ) :
    ∑ i : Fin 6, (f (left i) + f (right i)) = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, add_assoc]
  rfl

variable {six : Bool} {w : Fin 12 → Fin 34}

private theorem pick (h : Iso G u six w) (g : BookFree 34 3 15 G) (hm : AtMost G 12) :
    ∃ p q, active six p ∧ active six q ∧ p ≠ q ∧
      deg G (w (left p)) = 12 ∧ deg G (w (right p)) = 12 ∧
      deg G (w (left q)) = 12 ∧ deg G (w (right q)) = 12 := by
  let L := univ.filter (active six)
  let good := fun i => deg G (w (left i)) = 12 ∧ deg G (w (right i)) = 12
  have sz : L.card = if six then 6 else 5 := by
    unfold L active
    cases six <;> decide
  have a : ((L.filter good).card : ℤ) +
      (∑ i ∈ L, (t G 12 (w (left i)) + t G 12 (w (right i)))) ≥ (L.card : ℤ) := by
    rw [← sum_boole, ← sum_add_distrib, ← show ∑ _i ∈ L, (1:ℤ) = (L.card:ℤ) by simp]
    refine sum_le_sum fun i _ => ?_
    have := hm (w (left i))
    have := hm (w (right i))
    unfold t
    split <;> omega
  have b : ∑ i ∈ L, (t G 12 (w (left i)) + t G 12 (w (right i))) ≤ S G 12 u := by
    rw [S,h.2.1,sum_image h.1.injOn,← pairSum (fun i => t G 12 (w i))]
    exact sum_le_univ_sum_of_nonneg fun i => add_nonneg (tpos hm _) (tpos hm _)
  have d := h.bound g hm
  have db : S G 12 u + 2 ≤ (L.card : ℤ) := by
    rw [sz]
    cases six <;> simp at d ⊢ <;> omega
  have many : 1 < (L.filter good).card := by omega
  obtain ⟨p,q,hp,hq,ne⟩ := one_lt_card_iff.mp many
  simp only [L,good,mem_filter,mem_univ,true_and] at hp hq
  exact ⟨p,q,hp.1,hq.1,ne,hp.2.1,hp.2.2,hq.2⟩

-- First move block p to the front, then move the new location of q to slot 1.
private def place (p q : Fin 6) (i : Fin 12) : Fin 12 :=
  let swap := Equiv.swap 0 p
  let j := swap (Equiv.swap 1 (swap q) (block i))
  if i.val % 2 = 0 then left j else right j

private def extend (z : Fin 8) (i : Fin 12) : Fin 12 :=
  if h : i.val < 4 then (perm z ⟨i.val,h⟩).castLE (by decide) else i

private def Aut (six : Bool) (f : Fin 12 → Fin 12) : Prop :=
  ∀ i j, (f i = f j → i = j) ∧
    (TableEdge (table six) (f i) (f j) ↔ TableEdge (table six) i j)

private theorem Iso.relabel (h : Iso G u six w) {f} (a : Aut six f) : Iso G u six (w ∘ f) := by
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun {i j} => (a i j).1,rfl⟩
  refine ⟨h.1.comp bij.1, ?_, fun i j => (h.2.2 _ _).trans (a i j).2⟩
  rw [h.2.1, ← image_image, image_univ_of_surjective bij.2]

set_option maxHeartbeats 6000000 in
private theorem place_ok : ∀ six p q, active six p → active six q → p ≠ q →
    Aut six (place p q) ∧ place p q 0 = left p ∧ place p q 1 = right p ∧
      place p q 2 = left q ∧ place p q 3 = right q := by
  simp only [Aut,table_spec,active]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem extend_ok : ∀ six z, Aut six (extend z) := by
  simp only [Aut,table_spec,active]
  decide +kernel

def Pinned (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (E : List (ℕ × ℕ)) : Prop :=
  ∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G u = univ.image w ∧
    (∀ i j, G (w i) (w j) ↔ TableEdge E i j) ∧
    deg G (w 0) = 12 ∧ deg G (w 1) = 12 ∧ deg G (w 2) = 12 ∧ deg G (w 3) = 12 ∧
    ∃ n, rowMult G u ![w 0,w 1,w 2,w 3] = histogram n

private theorem pin (g : BookFree 34 3 15 G) (h : Iso G u six w)
    (d0 : deg G (w 0) = 12) (d1 : deg G (w 1) = 12)
    (d2 : deg G (w 2) = 12) (d3 : deg G (w 3) = 12) : Pinned G u (table six) := by
  have mem (i) : G u (w i) :=
    memH.mp (by rw [h.2.1]; exact mem_image_of_mem w (mem_univ i))
  have blue {i j} (ij : i ≠ j) (no : j ≠ mate i) : BluePair G (w i) (w j) :=
    ⟨h.1.ne ij, fun e => no ((table_spec six i j).mp ((h.2.2 i j).mp e)).2⟩
  have act (i : Fin 12) (hi : block i ≠ 5) : active six (block i) := Or.inl hi
  have loc (i) (hi : block i ≠ 5) : c G u (w i) = 1 :=
    (h.localDegree i).trans (if_pos (act i hi))
  have edge (i) (hi : block i ≠ 5) : G (w i) (w (mate i)) :=
    (h.2.2 _ _).mpr ((table_spec _ _ _).mpr ⟨act i hi,rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,z,n,eq⟩ := b315_d12_two_zero_p2_complete g h.root
    (mem 0) (mem 1) (mem 2) (mem 3) (loc 0 (by decide)) (loc 1 (by decide))
    (loc 2 (by decide)) (loc 3 (by decide)) (edge 0 (by decide)) (edge 2 (by decide))
    (blue (by decide) (by decide)) (blue (by decide) (by decide))
    (blue (by decide) (by decide)) (blue (by decide) (by decide)) d0 d1 d2 d3
  have h' := h.relabel (extend_ok six z)
  let v := ![w 0,w 1,w 2,w 3]
  have front (i : Fin 4) : w (i.castLE (by decide)) = v i := by
    rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with rfl|rfl|rfl|rfl <;> rfl
  have high (i : Fin 4) : deg G (v i) = 12 := by
    rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with rfl|rfl|rfl|rfl
    · exact d0
    · exact d1
    · exact d2
    · exact d3
  have rel (i : Fin 4) : (w ∘ extend z) (i.castLE (by decide)) = (v ∘ perm z) i := by
    simp only [Function.comp_apply, extend, Fin.val_castLE, dif_pos i.isLt, front]
  have top (i : Fin 4) : deg G ((w ∘ extend z) (i.castLE (by decide))) = 12 := by
    rw [rel]
    exact high _
  refine ⟨w ∘ extend z,h'.1,h'.2.1,h'.2.2,top 0,top 1,top 2,top 3,n,?_⟩
  refine Eq.trans (congrArg (rowMult G u) ?_) eq
  funext i
  rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with rfl|rfl|rfl|rfl
  · exact rel 0
  · exact rel 1
  · exact rel 2
  · exact rel 3

private theorem reduce (six : Bool) (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 (table six)) : Pinned G u (table six) := by
  obtain ⟨w,h⟩ := r
  change Iso G u six w at h
  obtain ⟨p,q,hp,hq,ne,d0,d1,d2,d3⟩ := pick h g hm
  obtain ⟨a,e0,e1,e2,e3⟩ := place_ok six p q hp hq ne
  apply pin g (h.relabel a) <;> simp only [Function.comp_apply,e0,e1,e2,e3] <;> assumption

end TwoZeroP2

theorem b315_d12_6P2_reduces_to_20 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_6P2) : Pinned G u table_d12_6P2 :=
  TwoZeroP2.reduce true g hm r

theorem b315_d12_5P2_2P1_reduces_to_20 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_5P2_2P1) : Pinned G u table_d12_5P2_2P1 :=
  TwoZeroP2.reduce false g hm r

end SATReductions
