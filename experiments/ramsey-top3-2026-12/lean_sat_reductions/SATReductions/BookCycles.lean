import SATReductions.Perimeter
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Reflection

noncomputable section
open Finset
open scoped Classical Fin.NatCast
namespace SATReductions

section Bounds
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u i j k l : Fin n}
variable (g : BookFree n 3 s G)
include g

theorem ovBlue (hi : G u i) (hj : G u j) (b : BluePair G i j) :
    ov G u i j ≤ deg G i + deg G j - ((n : ℤ) - s) - localC G (H G u) i j := by
  have := cap g b.1 b.2
  have := ovCount g hi hj
  omega

-- By common, c G u i is the degree of i inside H G u.
theorem three_col_bound (hi : G u i) (hj : G u j) (hk : G u k)
    (a : G i j) (b : G j k) (p : BluePair G i k) :
    deg G j ≤ (s : ℤ) + 3 + c G u i + c G u j + c G u k - deg G u := by
  have h : ∑ x ∈ B G u, (A G i x + A G j x + A G k x - 1) ≤
      ∑ x ∈ B G u, (A G i x * A G j x + A G i x * A G k x + A G j x * A G k x) := by
    refine sum_le_sum fun x _ => ?_
    rcases bit G i x with e|e <;> rcases bit G j x with f|f <;>
      rcases bit G k x with z|z <;> rw [e,f,z] <;> decide
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  change ext G u i + ext G u j + ext G u k - ((B G u).card : ℤ) ≤
    ov G u i j + ov G u i k + ov G u j k at h
  rw [extCount g hi, extCount g hj, extCount g hk, sizeB g u] at h
  have := hit (memH.mpr hj) a (g.sym b)
  have := ovRed g hi hj a
  have := ovRed g hj hk b
  have := ovBlue g hi hk p
  omega

theorem four_col_bound (hi : G u i) (hj : G u j) (hk : G u k) (hl : G u l)
    (a : G i j) (b : G j k) (e : G k l)
    (p : BluePair G i k) (q : BluePair G j l) (r : BluePair G i l) :
    deg G u + (2 * (n : ℤ) - 3 * s - 4) - c G u i - c G u j - c G u k - c G u l
      + localC G (H G u) i l ≤ deg G i + deg G l := by
  have h := (countFour G u i j k l).1
  unfold perimeter at h
  rw [extCount g hi, extCount g hj, extCount g hk, extCount g hl, sizeB g u] at h
  have := hit (memH.mpr hj) a (g.sym b)
  have := hit (memH.mpr hk) b (g.sym e)
  have := ovRed g hi hj a
  have := ovRed g hj hk b
  have := ovRed g hk hl e
  have := ovBlue g hi hk p
  have := ovBlue g hj hl q
  have := ovBlue g hi hl r
  omega

end Bounds

theorem row5_q2 (a b c d e : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) :
    2 * (a + b + c + d + e) - 3 ≤
      a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e := by
  have h := convex (a + b + c + d + e) 2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> omega

theorem b315_d12_C5_impossible {G : Fin 34 → Fin 34 → Prop} (g : BookFree 34 3 15 G)
    {u v0 v1 v2 v3 v4 : Fin 34} (hr : deg G u = 12)
    (h0 : G u v0) (h1 : G u v1) (h2 : G u v2) (h3 : G u v3) (h4 : G u v4)
    (d0 : c G u v0 = 2) (d1 : c G u v1 = 2) (d2 : c G u v2 = 2)
    (d3 : c G u v3 = 2) (d4 : c G u v4 = 2)
    (e01 : G v0 v1) (e12 : G v1 v2) (e23 : G v2 v3) (e34 : G v3 v4) (e40 : G v4 v0)
    (n02 : v0 ≠ v2) (b02 : ¬G v0 v2) (n03 : v0 ≠ v3) (b03 : ¬G v0 v3)
    (n13 : v1 ≠ v3) (b13 : ¬G v1 v3) (n14 : v1 ≠ v4) (b14 : ¬G v1 v4)
    (n24 : v2 ≠ v4) (b24 : ¬G v2 v4) : False := by
  have hsum : ∑ x ∈ B G u, (2 * (A G v0 x + A G v1 x + A G v2 x + A G v3 x + A G v4 x) - 3) ≤
      ∑ x ∈ B G u, (A G v0 x * A G v1 x + A G v0 x * A G v2 x + A G v0 x * A G v3 x + A G v0 x * A G v4 x +
        A G v1 x * A G v2 x + A G v1 x * A G v3 x + A G v1 x * A G v4 x +
        A G v2 x * A G v3 x + A G v2 x * A G v4 x + A G v3 x * A G v4 x) :=
    sum_le_sum fun x _ => row5_q2 _ _ _ _ _ (bit G v0 x) (bit G v1 x) (bit G v2 x) (bit G v3 x) (bit G v4 x)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  change 2 * (ext G u v0 + ext G u v1 + ext G u v2 + ext G u v3 + ext G u v4) - ((B G u).card : ℤ) * 3 ≤
    ov G u v0 v1 + ov G u v0 v2 + ov G u v0 v3 + ov G u v0 v4 +
    ov G u v1 v2 + ov G u v1 v3 + ov G u v1 v4 +
    ov G u v2 v3 + ov G u v2 v4 + ov G u v3 v4 at hsum
  rw [extCount g h0, extCount g h1, extCount g h2, extCount g h3, extCount g h4, sizeB g u] at hsum
  have o01 := ovRed g h0 h1 e01
  have o12 := ovRed g h1 h2 e12
  have o23 := ovRed g h2 h3 e23
  have o34 := ovRed g h3 h4 e34
  have o04 := ovRed g h0 h4 (g.sym e40)
  have o02 := ovBlue g h0 h2 ⟨n02, b02⟩; have l02 : 1 ≤ localC G (H G u) v0 v2 := hit (memH.mpr h1) e01 (g.sym e12)
  have o03 := ovBlue g h0 h3 ⟨n03, b03⟩; have l03 : 1 ≤ localC G (H G u) v0 v3 := hit (memH.mpr h4) (g.sym e40) e34
  have o13 := ovBlue g h1 h3 ⟨n13, b13⟩; have l13 : 1 ≤ localC G (H G u) v1 v3 := hit (memH.mpr h2) e12 (g.sym e23)
  have o14 := ovBlue g h1 h4 ⟨n14, b14⟩; have l14 : 1 ≤ localC G (H G u) v1 v4 := hit (memH.mpr h0) (g.sym e01) e40
  have o24 := ovBlue g h2 h4 ⟨n24, b24⟩; have l24 : 1 ≤ localC G (H G u) v2 v4 := hit (memH.mpr h3) e23 (g.sym e34)
  omega

theorem b315_high_cycle_impossible {G : Fin 34 → Fin 34 → Prop} (g : BookFree 34 3 15 G)
    {u v0 v1 v2 v3 v4 v5 : Fin 34}
    (hr : 13 ≤ deg G u)
    (h0 : G u v0) (h1 : G u v1) (h2 : G u v2) (h3 : G u v3) (h4 : G u v4) (h5 : G u v5)
    (d0 : c G u v0 = 2) (d1 : c G u v1 = 2) (d2 : c G u v2 = 2)
    (d3 : c G u v3 = 2) (d4 : c G u v4 = 2) (d5 : c G u v5 = 2)
    (e01 : G v0 v1) (e12 : G v1 v2) (e23 : G v2 v3) (e34 : G v3 v4) (e45 : G v4 v5)
    (n02 : v0 ≠ v2) (b02 : ¬G v0 v2)
    (n13 : v1 ≠ v3) (b13 : ¬G v1 v3)
    (n24 : v2 ≠ v4) (b24 : ¬G v2 v4)
    (n35 : v3 ≠ v5) (b35 : ¬G v3 v5)
    (n14 : v1 ≠ v4) (b14 : ¬G v1 v4) : False := by
  have t1 := three_col_bound g h0 h1 h2 e01 e12 ⟨n02,b02⟩
  have t4 := three_col_bound g h3 h4 h5 e34 e45 ⟨n35,b35⟩
  have f4 := four_col_bound g h1 h2 h3 h4 e12 e23 e34 ⟨n13,b13⟩ ⟨n24,b24⟩ ⟨n14,b14⟩
  have hl := lcPos G (H G u) v1 v4
  omega

theorem b315_d12_cycle_dist3 {G : Fin 34 → Fin 34 → Prop} (g : BookFree 34 3 15 G)
    {u v1 v2 v3 v4 : Fin 34}
    (hr : deg G u = 12) (hm : AtMost G 12)
    (h1 : G u v1) (h2 : G u v2) (h3 : G u v3) (h4 : G u v4)
    (d1 : c G u v1 = 2) (d2 : c G u v2 = 2) (d3 : c G u v3 = 2) (d4 : c G u v4 = 2)
    (e12 : G v1 v2) (e23 : G v2 v3) (e34 : G v3 v4)
    (n13 : v1 ≠ v3) (b13 : ¬G v1 v3)
    (n24 : v2 ≠ v4) (b24 : ¬G v2 v4)
    (n14 : v1 ≠ v4) (b14 : ¬G v1 v4) :
    11 ≤ deg G v1 ∧ 11 ≤ deg G v4 ∧ (12 - deg G v1) + (12 - deg G v4) ≤ 1 := by
  have f4 := four_col_bound g h1 h2 h3 h4 e12 e23 e34 ⟨n13,b13⟩ ⟨n24,b24⟩ ⟨n14,b14⟩
  have hl := lcPos G (H G u) v1 v4
  have m1 := hm v1
  have m4 := hm v4
  omega

variable {G : Fin 34 → Fin 34 → Prop} {u : Fin 34} {k : ℕ} [NeZero k]
  {v : Fin k → Fin 34}

structure HasInducedCycle (G : Fin 34 → Fin 34 → Prop) (u : Fin 34)
    (k : ℕ) [NeZero k] (v : Fin k → Fin 34) : Prop where
  inj : Function.Injective v
  mem : ∀ i, G u (v i)
  degree : ∀ i, c G u (v i) = 2
  adj : ∀ i j, G (v i) (v j) ↔ i + 1 = j ∨ j + 1 = i

namespace HasInducedCycle
variable (h : HasInducedCycle G u k v)
include h

theorem edge (i : Fin k) : G (v i) (v (i+1)) := (h.adj _ _).mpr (.inl rfl)

theorem skip (hk : 5 ≤ k) (i : Fin k) (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 3) :
    BluePair G (v i) (v (i + d)) := by
  have hn : (d : Fin k) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
    omega
  have ho : (1 : Fin k) ≠ (d : Fin k) := by
    intro e
    have := congrArg Fin.val e
    change (((1 : ℕ) : Fin k).val) = _ at this
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hs : (d : Fin k) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    intro e
    have := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
    omega
  refine ⟨fun e => hn (add_left_cancel ((h.inj e).symm.trans (add_zero i).symm)), ?_⟩
  rw [h.adj, add_assoc]
  exact fun e => e.elim (fun a => ho (add_left_cancel a))
    (fun a => hs (add_left_cancel (a.trans (add_zero i).symm)))

theorem skip2 (hk : 5 ≤ k) (i : Fin k) : BluePair G (v i) (v (i+2)) := by
  simpa using h.skip hk i 2 (by decide) (by decide)

theorem skip3 (hk : 5 ≤ k) (i : Fin k) : BluePair G (v i) (v (i+3)) := by
  simpa using h.skip hk i 3 (by decide) (by decide)

theorem dist3 (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) (hk : 5 ≤ k) (i : Fin k) :
    11 ≤ deg G (v i) ∧ 11 ≤ deg G (v (i+3)) ∧ t G 12 (v i) + t G 12 (v (i+3)) ≤ 1 := by
  have a : G (v (i+1)) (v (i+2)) := by
    simpa [add_assoc, one_add_one_eq_two] using h.edge (i+1)
  have b : G (v (i+2)) (v (i+3)) := by
    simpa [add_assoc, show (2 : Fin k) + 1 = 3 by norm_num] using h.edge (i+2)
  have p : BluePair G (v (i+1)) (v (i+3)) := by
    simpa [add_assoc, show (1 : Fin k) + 2 = 3 by norm_num] using h.skip2 hk (i+1)
  exact b315_d12_cycle_dist3 g hr hm (h.mem _) (h.mem _) (h.mem _) (h.mem _)
    (h.degree _) (h.degree _) (h.degree _) (h.degree _) (h.edge i) a b
    (h.skip2 hk i).1 (h.skip2 hk i).2 p.1 p.2 (h.skip3 hk i).1 (h.skip3 hk i).2

end HasInducedCycle

theorem b315_high_cycle_elim (g : BookFree 34 3 15 G) (hr : 13 ≤ deg G u)
    (hk : 5 ≤ k) (h : HasInducedCycle G u k v) : False := by
  have a := h.edge 0
  have b := h.edge 1
  have d := h.edge 2
  have e := h.edge 3
  have f := h.edge 4
  have p := h.skip2 hk 0
  have q := h.skip2 hk 1
  have r := h.skip2 hk 2
  have s := h.skip2 hk 3
  have z := h.skip3 hk 1
  norm_num at a b d e f p q r s z
  exact b315_high_cycle_impossible g hr (h.mem 0) (h.mem 1) (h.mem 2) (h.mem 3) (h.mem 4)
    (h.mem 5) (h.degree _) (h.degree _) (h.degree _) (h.degree _) (h.degree _) (h.degree _)
    a b d e f p.1 p.2 q.1 q.2 r.1 r.2 s.1 s.2 z.1 z.2

theorem b315_d12_C5_elim (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    {w : Fin 5 → Fin 34} (h : HasInducedCycle G u 5 w) : False := by
  refine b315_d12_C5_impossible g hr (h.mem 0) (h.mem 1) (h.mem 2) (h.mem 3) (h.mem 4)
    (h.degree _) (h.degree _) (h.degree _) (h.degree _) (h.degree _)
    (h.edge 0) (h.edge 1) (h.edge 2) (h.edge 3) (h.edge 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | exact h.inj.ne (by decide) | rw [h.adj]; decide

-- The edge tables use the encoders' vertex labels 1, …, d in component order.
def TableEdge (E : List (ℕ × ℕ)) {d : ℕ} (i j : Fin d) : Prop :=
  (i.val+1,j.val+1) ∈ E ∨ (j.val+1,i.val+1) ∈ E

def RootIso (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (d : ℕ) (E : List (ℕ × ℕ)) :=
  ∃ w : Fin d → Fin 34, Function.Injective w ∧ H G u = univ.image w ∧
    ∀ i j, G (w i) (w j) ↔ TableEdge E i j

private theorem tableCycle (g : BookFree 34 3 15 G) {d : ℕ} {E : List (ℕ × ℕ)}
    (r : RootIso G u d E) (f : Fin k → Fin d)
    (inj : ∀ i j, f i = f j → i = j)
    (adj : ∀ i j, TableEdge E (f i) (f j) ↔ i+1 = j ∨ j+1 = i)
    (two : ∀ i : Fin k, ∃ j l, j ≠ l ∧ i+1 = j ∧ l+1 = i) :
    deg G u = d ∧ ∃ w, HasInducedCycle G u k w := by
  obtain ⟨w, hw, hu, he⟩ := r
  have hm (i) : G u (w (f i)) := memH.mp (by rw [hu]; exact mem_image_of_mem w (mem_univ _))
  have ha (i j) := (he (f i) (f j)).trans (adj i j)
  refine ⟨by rw [← sizeH, hu, card_image_of_injective _ hw, card_univ, Fintype.card_fin],
    w ∘ f, hw.comp (fun {i j} => inj i j), hm, ?_, ha⟩
  intro i
  obtain ⟨j,l,jl,ij,li⟩ := two i
  refine le_antisymm (by simpa using g.red (hm i)) ?_
  rw [redCard]
  have sub : ({w (f j), w (f l)} : Finset _) ⊆ H G u ∩ H G ((w ∘ f) i) :=
    insert_subset (mem_inter.mpr ⟨memH.mpr (hm j), memH.mpr ((ha i j).mpr (.inl ij))⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨memH.mpr (hm l), memH.mpr ((ha i l).mpr (.inr li))⟩))
  have ne' : w (f j) ≠ w (f l) := fun e => jl (inj _ _ (hw e))
  have q := card_le_card sub
  simp [ne'] at q
  simp only [Function.comp_apply]
  exact_mod_cast q

theorem «d12_P1+P1+P1+P1+C5+C3» (g : BookFree 34 3 15 G)
    (r : RootIso G u 12 [(5,6),(6,7),(7,8),(8,9),(5,9),(10,11),(11,12),(10,12)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 5) g r ![4,5,6,7,8]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_d12_C5_elim g hr h

theorem «d12_P2+P2+P2+P1+C5» (g : BookFree 34 3 15 G)
    (r : RootIso G u 12 [(1,2),(3,4),(5,6),(8,9),(9,10),(10,11),(11,12),(8,12)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 5) g r ![7,8,9,10,11]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_d12_C5_elim g hr h

theorem «d13_P1+P1+P1+C10» (g : BookFree 34 3 15 G)
    (r : RootIso G u 13 [(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(4,13)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 10) g r ![3,4,5,6,7,8,9,10,11,12]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d13_P1+P1+P1+P1+C9» (g : BookFree 34 3 15 G)
    (r : RootIso G u 13 [(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(5,13)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 9) g r ![4,5,6,7,8,9,10,11,12]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d13_P1+P1+P1+P1+P1+C8» (g : BookFree 34 3 15 G)
    (r : RootIso G u 13 [(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(6,13)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 8) g r ![5,6,7,8,9,10,11,12]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d13_P2+P1+P1+P1+P1+P1+C6» (g : BookFree 34 3 15 G)
    (r : RootIso G u 13 [(1,2),(8,9),(9,10),(10,11),(11,12),(12,13),(8,13)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 6) g r ![7,8,9,10,11,12]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d14_P1+P1+P1+P1+C10» (g : BookFree 34 3 15 G)
    (r : RootIso G u 14 [(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(5,14)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 10) g r ![4,5,6,7,8,9,10,11,12,13]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d14_P1+P1+P1+P1+P1+C9» (g : BookFree 34 3 15 G)
    (r : RootIso G u 14 [(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(6,14)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 9) g r ![5,6,7,8,9,10,11,12,13]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

theorem «d14_P1+P1+P1+P1+P1+P1+C8» (g : BookFree 34 3 15 G)
    (r : RootIso G u 14 [(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(7,14)]) : False := by
  obtain ⟨hr,w,h⟩ := tableCycle (k := 8) g r ![6,7,8,9,10,11,12,13]
    (by decide) (by unfold TableEdge; decide) (by decide)
  exact b315_high_cycle_elim g (by omega) (by decide) h

end SATReductions
