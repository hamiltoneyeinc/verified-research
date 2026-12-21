import Parity
import HardCoreSpike

open Finset
namespace IdentitiesCore.BookGraph37

local notation "V" => Fin 37
variable (G : BookGraph37)


theorem no_regular (u : ℤ) (hu : u = -1 ∨ u = 1) (hx : ∀ i, G.x i = u) : False := by
  have hq : G.Q = 37 := by rcases hu with rfl|rfl <;> norm_num [Q, hx]
  have hw : G.W = 0 := by rw [G.compass_global, hq]; decide
  have he (i j : V) := zero_row (G.E_nonneg i) (zero_row G.w0 hw i) j
  let A := Matrix.of G.A
  have hd (i : V) : G.deg i = 17 + u := by rw [← hx i]; simp [x]
  have hj : A * Matrix.of (fun _ _ : V => (1 : ℤ)) =
      (17 + u) • Matrix.of (fun _ _ : V => (1 : ℤ)) := by
    ext i j
    simpa [Matrix.mul_apply, A, deg] using hd i
  have h2 (i j : V) : (A * A) i j =
      (10 + u + u) - (5 + u + u) * A i j + (if i = j then 7 - u else 0) := by
    change G.A2 i j = _
    rw [G.A2_eq, hx, hx, he, sub_zero]; rfl
  rcases hu with rfl|rfl
  · apply HardCoreSpike.no_srg_37_16_5_8 A G.loopless (by norm_num at hj; exact hj)
    ext i j
    rw [h2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> ring
  · apply HardCoreSpike.no_srg_37_18_5_12 A G.loopless (by norm_num at hj; exact hj)
    ext i j
    rw [h2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> ring

end IdentitiesCore.BookGraph37
