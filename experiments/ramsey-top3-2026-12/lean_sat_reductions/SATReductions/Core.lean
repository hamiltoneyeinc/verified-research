import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def A (G : Fin n → Fin n → Prop) (i j : Fin n) : ℤ := if G i j then 1 else 0
def H (G : Fin n → Fin n → Prop) (i : Fin n) := univ.filter (G i)
def B (G : Fin n → Fin n → Prop) (i : Fin n) := univ.filter fun j => i ≠ j ∧ ¬G i j
def deg (G : Fin n → Fin n → Prop) (i : Fin n) := ∑ j, A G i j
def c (G : Fin n → Fin n → Prop) (i j : Fin n) := ∑ k, A G i k * A G j k
-- On a blue pair both endpoints are counted by the product. See blueCard below.
def blue (G : Fin n → Fin n → Prop) (i j : Fin n) :=
  ∑ k, ((1 - A G i k) * (1 - A G j k) - (if k = i then 1 else 0) - (if k = j then 1 else 0))

structure BookFree (n r s : ℕ) (G : Fin n → Fin n → Prop) : Prop where
  sym : ∀ ⦃i j⦄, G i j → G j i
  loop : ∀ i, ¬ G i i
  red : ∀ ⦃i j⦄, G i j → c G i j ≤ (r : ℤ) - 1
  bound : ∀ ⦃i j⦄, i ≠ j → ¬G i j → blue G i j ≤ (s : ℤ) - 1

@[simp] theorem memH : v ∈ H G u ↔ G u v := by simp [H]
@[simp] theorem memB : v ∈ B G u ↔ u ≠ v ∧ ¬G u v := by simp [B]
theorem bit (G : Fin n → Fin n → Prop) (i j) : A G i j = 0 ∨ A G i j = 1 := by
  unfold A
  split <;> simp
theorem one (h : G u v) : A G u v = 1 := if_pos h
theorem zero (h : ¬G u v) : A G u v = 0 := if_neg h
theorem sqbit (G : Fin n → Fin n → Prop) (i j) : A G i j * A G i j = A G i j := by
  rcases bit G i j with h|h <;> simp [h]
theorem sumH (G : Fin n → Fin n → Prop) (i) (f : Fin n → ℤ) :
    ∑ j ∈ H G i, f j = ∑ j, A G i j * f j := by
  rw [H, sum_filter]
  simp [A, ite_mul]
theorem sizeH (G : Fin n → Fin n → Prop) (i) : ((H G i).card : ℤ) = deg G i := by
  simpa [deg] using sumH G i (fun _ => 1)
theorem common (G : Fin n → Fin n → Prop) (i j) :
    ∑ k ∈ H G i, A G j k = c G i j := sumH G i _
theorem csym (G : Fin n → Fin n → Prop) (i j) : c G i j = c G j i := by
  simp [c, mul_comm]
theorem diag (G : Fin n → Fin n → Prop) (i) : c G i i = deg G i := by
  simp [c, sqbit, deg]

variable (g : BookFree n 3 s G)
include g
theorem flipA (i j) : A G i j = A G j i := by
  have e : G i j ↔ G j i := ⟨fun h => g.sym h, fun h => g.sym h⟩
  simp [A, e]
theorem ne (h : G u v) : u ≠ v := by rintro rfl; exact g.loop _ h
theorem splitSum (i) (f : Fin n → ℤ) :
    ∑ j, f j = f i + ∑ j ∈ H G i, f j + ∑ j ∈ B G i, f j := by
  rw [← show ∑ j, (if i = j then f j else 0) = f i by simp, H, B,
      sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j; simp [g.loop]
  by_cases h : G i j <;> simp [e,h]
theorem sizeB (i) : ((B G i).card : ℤ) = n - 1 - deg G i := by
  have h := splitSum g i (fun _ => 1)
  simp [sizeH] at h
  omega
theorem cap (h : u ≠ v) (b : ¬ G u v) :
    c G u v ≤ deg G u + deg G v - ((n : ℤ) - s - 1) := by
  have t := g.bound h b
  unfold blue at t
  simp only [sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at t
  unfold deg c
  linarith
omit g in
theorem tight {α : Type} {S : Finset α} {f k : α → ℤ}
    (h : ∀ i ∈ S, f i ≤ k i) (e : ∑ i ∈ S, k i ≤ ∑ i ∈ S, f i) :
    ∀ i ∈ S, f i = k i := by
  intro i hi
  exact le_antisymm (h i hi) (le_of_not_gt fun t =>
    (not_lt_of_ge e) (sum_lt_sum h ⟨i,hi,t⟩))
omit g in
theorem single {α : Type} {S : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ S, 0 ≤ f i) {i} (hi : i ∈ S) : f i ≤ ∑ j ∈ S, f j :=
  single_le_sum h hi

omit g
theorem redCard (G : Fin n → Fin n → Prop) (i j) :
    c G i j = ((H G i ∩ H G j).card:ℤ) := by
  rw [← common,← show ∑ _x ∈ H G i ∩ H G j, (1:ℤ) = ((H G i ∩ H G j).card:ℤ) by simp]
  rw [show H G i ∩ H G j = (H G i).filter (G j) by ext; simp, sum_filter]
  rfl

theorem blueCard {r : ℕ} (a : BookFree n r s G) (d : u ≠ v) (b : ¬G u v) :
    blue G u v = ((B G u ∩ B G v).card:ℤ) := by
  rw [← show ∑ _x ∈ B G u ∩ B G v, (1:ℤ) = ((B G u ∩ B G v).card:ℤ) by simp]
  rw [show B G u ∩ B G v = univ.filter (fun x => x ∈ B G u ∧ x ∈ B G v) by ext; simp,
    sum_filter]
  unfold blue
  refine sum_congr rfl fun x _ => ?_
  have rev : ¬G v u := fun h => b (a.sym h)
  by_cases e : x = u
  · subst x; simp [A,a.loop,rev,d]
  by_cases f : x = v
  · subst x; simp [A,a.loop,b,Ne.symm d]
  by_cases p : G u x <;> by_cases q : G v x <;> simp [A,p,q,e,f,Ne.symm e,Ne.symm f]
