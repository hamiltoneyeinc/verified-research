import RegularBridge
import Terminals
import Five
import Singleton

namespace BookRamsey612
open IdentitiesCore Finset

theorem no_book_ramsey_6_12_37 (G : BookGraph37) : False := by
  by_cases top : ∃ i, G.x i = 1
  · obtain ⟨i, hi⟩ := top
    exact G.no_regular 1 (Or.inr rfl) (G.at18 i hi)
  have mx (i) : G.x i ≤ 0 := by
    have := G.x1 i
    have : G.x i ≠ 1 := fun e => top ⟨_, e⟩
    omega
  have two (i) : G.x i = -1 ∨ G.x i = 0 := by
    have := G.xm1 mx i
    have := mx i
    omega
  by_cases reg : ∃ i, G.x i = 0
  · have C : G.Classes := ⟨two, reg⟩
    rcases C.small with h|h|h
    · obtain ⟨v,hv⟩ := card_eq_one.mp (show G.X.card = 1 by unfold BookGraph37.h at h; omega)
      exact BookGraph37.One.impossible (show G.One v from ⟨C,hv⟩)
    · exact C.three h
    · exact C.five h
  · exact G.no_regular (-1) (Or.inl rfl) fun i => (two i).resolve_right (fun e => reg ⟨i,e⟩)

theorem ramsey_book_6_12_le_37
    (Adj : Fin 37 → Fin 37 → Prop) [DecidableRel Adj]
    (hsymm : ∀ i j, Adj i j → Adj j i)
    (hloop : ∀ i, ¬ Adj i i)
    (hred : ∀ i j, i ≠ j → Adj i j →
      (Finset.univ.filter (fun k : Fin 37 => Adj i k ∧ Adj j k)).card ≤ 5)
    (hblue : ∀ i j, i ≠ j → ¬ Adj i j →
      (Finset.univ.filter (fun k : Fin 37 => k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k)).card ≤ 11) :
    False := by
  let A (i j : Fin 37) : ℤ := if Adj i j then 1 else 0
  have sym (i j) : A i j = A j i := by
    by_cases h : Adj i j
    · simp [A,h,hsymm _ _ h]
    · simp [A,h, show ¬ Adj j i from fun e => h (hsymm _ _ e)]
  refine no_book_ramsey_6_12_37 {
    A := A
    symm := sym
    loopless := fun i => by simp [A,hloop i]
    zero_one := fun i j => by unfold A; split <;> simp
    red_book := ?_
    blue_book := ?_ }
  · intro i j ne ha
    have h := hred i j ne (by simpa [A] using ha)
    have pt (k) : A i k * A k j = if Adj i k ∧ Adj j k then (1 : ℤ) else 0 := by
      rw [sym k j]
      by_cases a : Adj i k <;> by_cases b : Adj j k <;> simp [A,a,b]
    simp_rw [pt]
    rw [← sum_filter]
    simpa using (Int.ofNat_le.mpr h)
  · intro i j ne ha
    have h := hblue i j ne (by simpa [A] using ha)
    have pt (k) : A k j = 0 ↔ ¬ Adj j k := by rw [sym k j]; simp [A]
    have pi (k) : A i k = 0 ↔ ¬ Adj i k := by simp [A]
    simp only [pt,pi]
    rw [← sum_filter]
    simpa using (Int.ofNat_le.mpr h)

end BookRamsey612

#print axioms BookRamsey612.ramsey_book_6_12_le_37
