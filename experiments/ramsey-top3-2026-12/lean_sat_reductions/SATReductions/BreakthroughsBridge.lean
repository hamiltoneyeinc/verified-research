import SATReductions.BookCycles
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Action.Defs

noncomputable section
open Finset
open scoped Classical Fin.NatCast
namespace SATReductions

variable {G : Fin 34 → Fin 34 → Prop} {u : Fin 34} {k : ℕ} {v : Fin k → Fin 34}

def incidence (G : Fin 34 → Fin 34 → Prop) (v : Fin k → Fin 34) (x : Fin 34) :
    Fin k → Bool := fun i => if G (v i) x then true else false

def rowMult (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (v : Fin k → Fin 34)
    (p : Fin k → Bool) : ℤ := ((B G u).filter fun x => incidence G v x = p).card

private def ind (r p : Fin k → Bool) : ℤ := if r = p then 1 else 0
private def entry (r : Fin k → Bool) (i : Fin k) := (r i).toInt
private def pair (r : Fin k → Bool) (i j : Fin k) := entry r i * entry r j

private theorem sum_ind (p : Fin k → Bool) :
    ∑ x ∈ B G u, ind (incidence G v x) p = rowMult G u v p := by
  unfold ind rowMult
  rw [sum_boole]

private theorem col_inc (x : Fin 34) (i : Fin k) :
    entry (incidence G v x) i = A G (v i) x := by
  unfold entry incidence A
  split <;> rfl

private theorem sum_entry (i : Fin k) :
    ∑ x ∈ B G u, entry (incidence G v x) i = ext G u (v i) := by
  simp only [col_inc, ext]

private theorem sum_pair (i j : Fin k) :
    ∑ x ∈ B G u, pair (incidence G v x) i j = ov G u (v i) (v j) := by
  simp only [pair, col_inc, ov, localC]

private theorem off_support {P : (Fin k → Bool) → Prop}
    (h : ∀ x ∈ B G u, P (incidence G v x)) (p) (hp : ¬P p) : rowMult G u v p = 0 := by
  rw [← sum_ind]
  refine sum_eq_zero fun x hx => ?_
  unfold ind
  apply if_neg
  intro e
  exact hp (e ▸ h x hx)

-- A row lower bound and column upper bounds with equal totals are both tight.
private theorem balance {m : ℕ} (S : Finset (Fin 34)) (f : Fin 34 → Fin m → ℤ)
    (b : ℤ) (rows : ∀ x ∈ S, 0 ≤ b + ∑ i, f x i)
    (a : ℤ) (cols : ∀ i, ∑ x ∈ S, f x i ≤ a) (eq : (S.card : ℤ)*b + m*a = 0) :
    (∀ x ∈ S, b + ∑ i, f x i = 0) ∧ ∀ i, ∑ x ∈ S, f x i = a := by
  have l := sum_nonneg rows
  have r := sum_le_sum (s := univ) (fun i _ => cols i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at l
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at r
  constructor
  · apply (sum_eq_zero_iff_of_nonneg rows).mp
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    omega
  · intro i
    refine tight (S := univ) (fun j _ => cols j) ?_ i (mem_univ i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega

section Cycle
variable [NeZero k] (g : BookFree 34 3 15 G) (h : HasInducedCycle G u k v)
include g h

private theorem margin (i : Fin k) : ext G u (v i) = 9 - t G 12 (v i) := by
  rw [extCount g (h.mem i), h.degree, t]
  omega

private theorem adjacent (i : Fin k) : ov G u (v i) (v (i+1)) ≤ 1 :=
  ovRed g (h.mem _) (h.mem _) (h.edge i)

private theorem nextTwo (hk : 5 ≤ k) (i : Fin k) :
    ov G u (v i) (v (i+2)) ≤ 4 - t G 12 (v i) - t G 12 (v (i+2)) := by
  have a : G (v (i+1)) (v (i+2)) := by
    simpa [add_assoc, one_add_one_eq_two] using h.edge (i+1)
  have := hit (memH.mpr (h.mem _)) (h.edge i) (g.sym a)
  have := ovBlue g (h.mem _) (h.mem _) (h.skip2 hk i)
  unfold t
  omega

private theorem nextThree (hk : 5 ≤ k) (i : Fin k) :
    ov G u (v i) (v (i+3)) ≤ 5 - t G 12 (v i) - t G 12 (v (i+3)) := by
  have := ovBlue g (h.mem _) (h.mem _) (h.skip3 hk i)
  have := lcPos G (H G u) (v i) (v (i+3))
  unfold t
  omega
end Cycle

private theorem outside (g : BookFree 34 3 15 G) (hr : deg G u = 12) :
    ((B G u).card : ℤ) = 21 := by have := sizeB g u; omega

def supportRow (L : List (Fin k)) : Fin k → Bool := fun j => L.contains j

namespace C6
def X (i : Fin 6) := supportRow [i,i+1,i+3]
def Y (i : Fin 6) := supportRow [i,i+1,i+4]
def Z (i : Fin 6) := supportRow [i,i+3]
def K (i : Fin 6) := supportRow [i,i+2,i+4]
def Allowed (r : Fin 6 → Bool) := ∃ i, r = X i ∨ r = Y i ∨ r = Z i ∨ r = K i

def Matrix (m : (Fin 6 → Bool) → ℤ) (a : Fin 6 → ℤ) : Prop :=
  (∀ i, m (X i) = a i ∧ m (Y i) = 1 - a i ∧ m (Z i) = 3 ∧
    m (K i) = 3 - a (i+5) + a (i+2)) ∧ ∀ p, ¬Allowed p → m p = 0

def Cases (a : Fin 6 → ℤ) := a = ![0,0,0,0,0,0] ∨ a = ![0,1,0,1,0,1] ∨
    a = ![1,0,1,0,1,0] ∨ a = ![1,1,1,1,1,1]

-- Twice the six-column pair slack plus all six consecutive triple slacks.
private def loss (r : Fin 6 → Bool) (i : Fin 6) :=
  2 - 4 * entry r i - 3 * entry r (i+2) + 4 * pair r i (i+1) +
    3 * pair r i (i+2) + pair r i (i+3)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem row : ∀ r : Fin 6 → Bool, 0 ≤ ∑ i, loss r i ∧
    ((∑ i, loss r i) = 0 → Allowed r ∧ 2 ≤ ∑ i, entry r i ∧ (∑ i, entry r i) ≤ 3) := by
  unfold Allowed
  decide

private theorem identities : ∀ r : Fin 6 → Bool, Allowed r → ∀ i,
    ind r (X i) + ind r (Y i) = pair r i (i+1) ∧
    ind r (X i) + ind r (Y (i+2)) = pair r i (i+3) + pair r i (i+2) +
      pair r i (i+1) - entry r i ∧
    ind r (Z i) + ind r (X (i+3)) + ind r (Y (i+5)) =
      entry r i - pair r i (i+2) - pair r i (i+1) ∧
    ind r (K i) + ind r (X (i+5)) + ind r (Y (i+2)) = pair r i (i+2) := by
  unfold Allowed
  decide

variable {w : Fin 6 → Fin 34}

private theorem saturated (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) (h : HasInducedCycle G u 6 w) :
    (∀ x ∈ B G u, (∑ i, loss (incidence G w x) i) = 0) ∧
    ∀ i, deg G (w i) = 12 ∧ ext G u (w i) = 9 ∧ ov G u (w i) (w (i+1)) = 1 ∧
      ov G u (w i) (w (i+2)) = 4 ∧ ov G u (w i) (w (i+3)) = 5 := by
  have bound (i : Fin 6) :
      (∑ x ∈ B G u, loss (incidence G w x) i) ≤ 0 ∧
      ((∑ x ∈ B G u, loss (incidence G w x) i) = 0 →
      t G 12 (w (i+3)) = 0 ∧ ov G u (w i) (w (i+1)) = 1 ∧
      ov G u (w i) (w (i+2)) = 4 - t G 12 (w i) - t G 12 (w (i+2)) ∧
      ov G u (w i) (w (i+3)) = 5 - t G 12 (w i) - t G 12 (w (i+3))) := by
    simp only [loss, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, outside g hr, sum_entry, sum_pair, margin g h]
    have := adjacent g h i
    have := nextTwo g h (by decide) i
    have := nextThree g h (by decide) i
    have z : 0 ≤ t G 12 (w (i+3)) := sub_nonneg.mpr (hm _)
    omega
  obtain ⟨rows,cols⟩ := balance (B G u) (fun x => loss (incidence G w x)) 0
    (fun x _ => by simpa using (row (incidence G w x)).1) 0 (fun i => (bound i).1) (by simp)
  have sat (i) := (bound i).2 (cols i)
  have z (i : Fin 6) : t G 12 (w i) = 0 := by
    simpa using (sat (i-3)).1
  refine ⟨by simpa using rows, fun i => ?_⟩
  have degs := z i
  unfold t at degs
  exact ⟨by omega, by rw [margin g h, z]; decide, by simpa only [z, sub_zero] using (sat i).2⟩

private theorem period {a : Fin 6 → ℤ} (bits : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (per : ∀ i, a i = a (i+2)) : Cases a := by
  let b := fun i => a i == 1
  have be : (fun i => (b i).toInt) = a := by
    funext i
    have := bits i
    rcases show a i = 0 ∨ a i = 1 by omega with h | h <;> simp [b, h]
  have finite : ∀ f : Fin 6 → Bool, (∀ i, f i = f (i+2)) → Cases (fun i => (f i).toInt) := by
    unfold Cases
    decide
  rw [← be]
  exact finite b (fun i => by simp only [b, ← per i])

end C6

theorem b315_d12_C6_forced (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) {w : Fin 6 → Fin 34} (h : HasInducedCycle G u 6 w) :
    (∀ i, deg G (w i) = 12) ∧ ∀ x ∈ B G u,
      2 ≤ ∑ i, A G (w i) x ∧ (∑ i, A G (w i) x) ≤ 3 := by
  obtain ⟨rows,cols⟩ := C6.saturated g hr hm h
  refine ⟨fun i => (cols i).1, fun x hx => ?_⟩
  simpa only [col_inc] using ((C6.row _).2 (rows x hx)).2

open C6 in
theorem b315_d12_C6_matrix_complete (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) {w : Fin 6 → Fin 34} (h : HasInducedCycle G u 6 w) :
    ∃ a, C6.Cases a ∧ C6.Matrix (rowMult G u w) a := by
  obtain ⟨rows,cols⟩ := C6.saturated g hr hm h
  have ok (x) (hx : x ∈ B G u) := ((C6.row _).2 (rows x hx)).1
  have eqs (i : Fin 6) :
      rowMult G u w (X i) + rowMult G u w (Y i) = 1 ∧
      rowMult G u w (X i) + rowMult G u w (Y (i+2)) = 1 ∧
      rowMult G u w (Z i) + rowMult G u w (X (i+3)) + rowMult G u w (Y (i+5)) = 4 ∧
      rowMult G u w (K i) + rowMult G u w (X (i+5)) + rowMult G u w (Y (i+2)) = 4 := by
    have e := fun x hx => identities _ (ok x hx) i
    have a := sum_congr rfl fun x hx => (e x hx).1
    have b := sum_congr rfl fun x hx => (e x hx).2.1
    have c := sum_congr rfl fun x hx => (e x hx).2.2.1
    have d := sum_congr rfl fun x hx => (e x hx).2.2.2
    obtain ⟨_,m,o,p,q⟩ := cols i
    simp only [sum_add_distrib, sum_sub_distrib, sum_entry, sum_pair, sum_ind, m,o,p,q] at a b c d
    exact ⟨a, b.trans (by decide), c.trans (by decide), d⟩
  refine ⟨fun i => rowMult G u w (X i), period ?_ ?_, ?_, off_support ok⟩
  · intro i
    have := (eqs i).1
    have nn (p) : 0 ≤ rowMult G u w p := Int.natCast_nonneg _
    have := nn (X i)
    have := nn (Y i)
    omega
  · intro i
    exact add_right_cancel ((eqs i).2.1.trans (eqs (i+2)).1.symm)
  · intro i
    obtain ⟨a,_,b,c⟩ := eqs i
    have d := (eqs (i+3)).2.1
    rw [add_assoc, show (3 : Fin 6)+2 = 5 by decide] at d
    have := (eqs (i+2)).1
    dsimp only
    omega

namespace C7
def X (i : Fin 7) := supportRow [i,i+2,i+4]
def Y (i : Fin 7) := supportRow [i,i+1,i+4]
def Z (i : Fin 7) := supportRow [i-2,i+2]
def Allowed (r : Fin 7 → Bool) := ∃ i, r = X i ∨ r = Y i ∨ r = Z i

def Matrix (m : (Fin 7 → Bool) → ℤ) (d : Fin 7 → ℤ) : Prop :=
  (∀ i, m (X i) = 2 - d (i+2) ∧ m (Y i) = 1 ∧ m (Z i) = d i) ∧
  ∀ p, ¬Allowed p → m p = 0

def Cases (d : Fin 7 → ℤ) := d = ![0,0,0,0,0,0,0] ∨ d = ![1,0,0,0,0,0,0] ∨
    d = ![1,1,0,0,0,0,0] ∨ d = ![1,0,1,0,0,0,0] ∨ d = ![1,1,1,0,0,0,0]

-- The sum of triple slacks minus (3 - weight) is 4 + ∑ loss.
private def loss (r : Fin 7 → Bool) (i : Fin 7) :=
  2 * pair r i (i+1) + pair r i (i+2) - entry r i - entry r (i+2)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem row : ∀ r : Fin 7 → Bool, 0 ≤ 4 + ∑ i, loss r i ∧
    (4 + ∑ i, loss r i = 0 → Allowed r) := by
  unfold Allowed
  decide

private theorem identities : ∀ r : Fin 7 → Bool, Allowed r → ∀ i,
    ind r (Y i) = pair r i (i+1) ∧
    ind r (X i) + ind r (X (i+2)) = pair r (i+2) (i+2+2) ∧
    ind r (Z (i+1)) = 1 + pair r i (i+1) + pair r (i+1) (i+1+1) + pair r i (i+2) -
      entry r i - entry r (i+1) - entry r (i+2) := by
  unfold Allowed
  decide

-- Stepping by two goes around the odd cycle, negating the error at each step.
private theorem unique (f : Fin 7 → ℤ) (e : ∀ i, f i + f (i+2) = 0) : ∀ i, f i = 0 := by
  have a : f 0 + f 2 = 0 := e 0
  have b : f 2 + f 4 = 0 := e 2
  have c : f 4 + f 6 = 0 := e 4
  have d : f 6 + f 1 = 0 := e 6
  have l : f 1 + f 3 = 0 := e 1
  have m : f 3 + f 5 = 0 := e 3
  have n : f 5 + f 0 = 0 := e 5
  intro i
  rcases (show ∀ j : Fin 7, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by decide) i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

variable {w : Fin 7 → Fin 34}

private theorem exactRows (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (h : HasInducedCycle G u 7 w) : Matrix (rowMult G u w) (fun i => t G 12 (w i)) := by
  have bound (i : Fin 7) :
      (∑ x ∈ B G u, loss (incidence G w x) i) ≤ -12 ∧
      ((∑ x ∈ B G u, loss (incidence G w x) i) = -12 →
      ov G u (w i) (w (i+1)) = 1 ∧
      ov G u (w i) (w (i+2)) = 4 - t G 12 (w i) - t G 12 (w (i+2))) := by
    simp only [loss, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_entry, sum_pair, margin g h]
    have := adjacent g h i
    have := nextTwo g h (by decide) i
    omega
  obtain ⟨rows,cols⟩ := balance (B G u) (fun x => loss (incidence G w x)) 4
    (fun x _ => (row _).1) (-12) (fun i => (bound i).1) (by rw [outside g hr]; decide)
  have sat (i) := (bound i).2 (cols i)
  have ok (x) (hx : x ∈ B G u) := (row _).2 (rows x hx)
  have eqs (i : Fin 7) :
      rowMult G u w (Y i) = 1 ∧
      rowMult G u w (X i) + rowMult G u w (X (i+2)) =
        4 - t G 12 (w (i+2)) - t G 12 (w (i+2+2)) ∧
      rowMult G u w (Z (i+1)) = t G 12 (w (i+1)) := by
    have e := fun x hx => identities _ (ok x hx) i
    have a := sum_congr rfl fun x hx => (e x hx).1
    have b := sum_congr rfl fun x hx => (e x hx).2.1
    have c := sum_congr rfl fun x hx => (e x hx).2.2
    simp only [sum_add_distrib, sum_sub_distrib, sum_entry, sum_pair, sum_ind, sum_const,
      nsmul_eq_mul, outside g hr, margin g h, (sat i).1, (sat (i+1)).1,
      (sat i).2, (sat (i+2)).2] at a b c
    exact ⟨a,b,by omega⟩
  have ux := unique (fun i => rowMult G u w (X i) - (2 - t G 12 (w (i+2)))) (by
    intro i
    have := (eqs i).2.1
    omega)
  exact ⟨fun i => ⟨sub_eq_zero.mp (ux i), (eqs i).1, by simpa using (eqs (i-1)).2.2⟩,
    off_support ok⟩

private theorem orient : ∀ f : Fin 7 → Bool, (∀ i, (f i).toInt + (f (i+3)).toInt ≤ 1) →
    ∃ r : Fin 7, Cases (fun i => (f (r+i)).toInt) := by
  unfold Cases
  decide

def reindex (w : Fin 7 → Fin 34) (rot : Fin 7) (rev : Bool) :=
  fun i => w (if rev then rot - i else rot + i)
end C7

theorem b315_d12_C7_matrix_complete (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) {w : Fin 7 → Fin 34} (h : HasInducedCycle G u 7 w) :
    ∃ rot rev, let z := C7.reindex w rot rev
               let d := fun i => t G 12 (z i)
               C7.Cases d ∧ C7.Matrix (rowMult G u z) d := by
  let f := fun i => t G 12 (w i) == 1
  have fe (i) : (f i).toInt = t G 12 (w i) := by
    have := (h.dist3 g hr hm (by decide) i).1
    have := hm (w i)
    rcases show t G 12 (w i) = 0 ∨ t G 12 (w i) = 1 by unfold t; omega with e | e <;>
      simp [f,e]
  obtain ⟨r,hc⟩ := C7.orient f (fun i => by
    rw [fe,fe]
    exact (h.dist3 g hr hm (by decide) i).2.2)
  simp only [fe] at hc
  refine ⟨r,false,hc,C7.exactRows g hr ?_⟩
  change HasInducedCycle G u 7 (fun i => w (r+i))
  refine ⟨fun _ _ e => add_left_cancel (h.inj e), fun _ => h.mem _, fun _ => h.degree _, ?_⟩
  intro i j
  simp only [h.adj, add_assoc, add_right_inj]

namespace Four
-- The first bit is the vertex at the chosen origin. The parameters a and b are the
-- multiplicities of 1011 and 1101. Each triple contributes to three pairs.
def histogram (s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 a b : ℤ)
    (p : Fin 4 → Bool) : ℤ :=
  match p 0, p 1, p 2, p 3 with
  | true, false, false, false => s0 - p01 - p02 - p03 + a + b
  | false, true, false, false => s1 - p01 - p12 - p13 + b
  | false, false, true, false => s2 - p02 - p12 - p23 + a
  | false, false, false, true => s3 - p03 - p13 - p23 + a + b
  | true, true, false, false => p01 - b
  | true, false, true, false => p02 - a
  | true, false, false, true => p03 - a - b
  | false, true, true, false => p12
  | false, true, false, true => p13 - b
  | false, false, true, true => p23 - a
  | true, false, true, true => a
  | true, true, false, true => b
  | _, _, _, _ => 0

def Matrix (d0 d1 d2 missing a b : ℤ) :=
  histogram (9-d0) (9-d1) (9-d2) 9 1 (4-d0-d2) (5-d0-missing) 1 (4-d1) 1 a b

def Cases (d0 d1 d2 missing a b : ℤ) : Prop :=
  (d0 = 1 ∧ (d1 = 0 ∨ d1 = 1) ∧ (d2 = 0 ∨ d2 = 1) ∧ missing = 0 ∧ a = 0 ∧ b = 0) ∨
  (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧
    ((missing = 1 ∧ a = 0 ∧ b = 0) ∨ (missing = 0 ∧ a = 1 ∧ b = 0) ∨
     (missing = 0 ∧ a = 0 ∧ b = 1)))

private def L (r : Fin 4 → Bool) :=
  1 + pair r 0 1 + pair r 0 2 + pair r 0 3 + pair r 1 2 + pair r 1 3 + pair r 2 3 -
    entry r 0 - entry r 1 - entry r 2 - entry r 3

private def T (r : Fin 4 → Bool) (i j k : Fin 4) :=
  1 + pair r i j + pair r i k + pair r j k - entry r i - entry r j - entry r k

private def Allowed (r : Fin 4 → Bool) :=
  L r = 0 ∨ (T r 0 1 2 = 0 ∧ T r 1 2 3 = 0)

private def extraA := supportRow (k := 4) [0,2,3]
private def extraB := supportRow (k := 4) [0,1,3]

private theorem row : ∀ r : Fin 4 → Bool,
    0 ≤ L r ∧ 0 ≤ T r 0 1 2 ∧ 0 ≤ T r 1 2 3 ∧
    (Allowed r → L r = ind r extraA + ind r extraB ∧
      ∀ p, ind r p = histogram (entry r 0) (entry r 1) (entry r 2) (entry r 3)
        (pair r 0 1) (pair r 0 2) (pair r 0 3) (pair r 1 2) (pair r 1 3) (pair r 2 3)
        (ind r extraA) (ind r extraB) p) := by
  unfold Allowed
  decide

variable {w : Fin 4 → Fin 34}

private theorem recover (ok : ∀ x ∈ B G u, Allowed (incidence G w x)) :
    rowMult G u w = histogram (ext G u (w 0)) (ext G u (w 1)) (ext G u (w 2)) (ext G u (w 3))
      (ov G u (w 0) (w 1)) (ov G u (w 0) (w 2)) (ov G u (w 0) (w 3))
      (ov G u (w 1) (w 2)) (ov G u (w 1) (w 3)) (ov G u (w 2) (w 3))
      (rowMult G u w extraA) (rowMult G u w extraB) := by
  funext p
  have e := sum_congr rfl fun x hx => ((row _).2.2.2 (ok x hx)).2 p
  unfold histogram at e ⊢
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    simpa only [h0,h1,h2,h3,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,
      sum_ind,sum_const_zero] using e

set_option maxHeartbeats 1500000 in
private theorem complete (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    {d0 d1 d2 : ℤ}
    (orient : (d0 = 1 ∧ 0 ≤ d1 ∧ d1 ≤ 1 ∧ 0 ≤ d2 ∧ d2 ≤ 1) ∨
      (d0 = 0 ∧ d1 = 0 ∧ d2 = 0))
    (s0 : ext G u (w 0) = 9-d0) (s1 : ext G u (w 1) = 9-d1)
    (s2 : ext G u (w 2) = 9-d2) (s3 : ext G u (w 3) = 9)
    (p01 : ov G u (w 0) (w 1) ≤ 1) (p02 : ov G u (w 0) (w 2) ≤ 4-d0-d2)
    (p03 : ov G u (w 0) (w 3) ≤ 5-d0) (p12 : ov G u (w 1) (w 2) ≤ 1)
    (p13 : ov G u (w 1) (w 3) ≤ 4-d1) (p23 : ov G u (w 2) (w 3) ≤ 1) :
    ∃ missing a b, Cases d0 d1 d2 missing a b ∧ rowMult G u w = Matrix d0 d1 d2 missing a b := by
  have low := sum_nonneg (s := B G u) (fun x _ => (row (incidence G w x)).1)
  have left := sum_nonneg (s := B G u) (fun x _ => (row (incidence G w x)).2.1)
  have right := sum_nonneg (s := B G u) (fun x _ => (row (incidence G w x)).2.2.1)
  simp only [L,T,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,sum_const,
    nsmul_eq_mul,outside g hr,s0,s1,s2,s3] at low left right
  have ok : ∀ x ∈ B G u, Allowed (incidence G w x) := by
    rcases orient with d|d
    · have l : ∑ x ∈ B G u, L (incidence G w x) = 0 := by
        simp only [L,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,sum_const,
          nsmul_eq_mul,outside g hr,s0,s1,s2,s3]
        omega
      exact fun x hx => .inl ((sum_eq_zero_iff_of_nonneg (fun y _ => (row _).1)).mp l x hx)
    · have a : ∑ x ∈ B G u, T (incidence G w x) 0 1 2 = 0 := by
        simp only [T,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,sum_const,
          nsmul_eq_mul,outside g hr,s0,s1,s2]
        omega
      have b : ∑ x ∈ B G u, T (incidence G w x) 1 2 3 = 0 := by
        simp only [T,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,sum_const,
          nsmul_eq_mul,outside g hr,s1,s2,s3]
        omega
      exact fun x hx => .inr
        ⟨(sum_eq_zero_iff_of_nonneg (fun y _ => (row _).2.1)).mp a x hx,
         (sum_eq_zero_iff_of_nonneg (fun y _ => (row _).2.2.1)).mp b x hx⟩
  have e := sum_congr rfl fun x hx => ((row _).2.2.2 (ok x hx)).1
  simp only [L,sum_add_distrib,sum_sub_distrib,sum_entry,sum_pair,sum_const,
    nsmul_eq_mul,outside g hr,s0,s1,s2,s3,sum_ind] at e
  have na : 0 ≤ rowMult G u w extraA := Int.natCast_nonneg _
  have nb : 0 ≤ rowMult G u w extraB := Int.natCast_nonneg _
  refine ⟨5-d0-ov G u (w 0) (w 3), rowMult G u w extraA, rowMult G u w extraB,
    by unfold Cases; omega, ?_⟩
  rw [recover ok, Matrix, s0, s1, s2, s3]
  congr 1 <;> omega
end Four

def cycleWindow [NeZero k] (v : Fin k → Fin 34) (r : Fin k) : Fin 4 → Fin 34 :=
  ![v r, v (r+1), v (r+2), v (r+3)]

theorem b315_d12_Ck_4col_complete [NeZero k] (g : BookFree 34 3 15 G) (hr : deg G u = 12)
    (hm : AtMost G 12) (hk : 8 ≤ k) (h : HasInducedCycle G u k v) :
    ∃ r : Fin k, let w := cycleWindow v r
                 let d := fun i => t G 12 (w i)
                 d 3 = 0 ∧ ∃ missing a b, Four.Cases (d 0) (d 1) (d 2) missing a b ∧
                   rowMult G u w = Four.Matrix (d 0) (d 1) (d 2) missing a b := by
  have five : 5 ≤ k := by omega
  have dist := h.dist3 g hr hm five
  have bitD (i) : 0 ≤ t G 12 (v i) ∧ t G 12 (v i) ≤ 1 := by
    have := (dist i).1
    have := hm (v i)
    unfold t
    omega
  obtain ⟨r,_,top⟩ := exists_max_image univ (fun i => t G 12 (v i)) univ_nonempty
  have ub (i) := top i (mem_univ i)
  have last : t G 12 (v (r+3)) = 0 := by
    have := bitD (r+3)
    have := ub (r+3)
    have := (dist r).2.2
    omega
  refine ⟨r, last, Four.complete (w := cycleWindow v r) g hr ?_ (margin g h r)
    (margin g h (r+1)) (margin g h (r+2)) ?_ (adjacent g h r) (nextTwo g h five r)
    ?_ ?_ ?_ ?_⟩
  · have := bitD r
    have := bitD (r+1)
    have := bitD (r+2)
    have := ub (r+1)
    have := ub (r+2)
    by_cases e : t G 12 (v r) = 1
    · exact .inl ⟨e, (bitD _).1, (bitD _).2, bitD _⟩
    · exact .inr ⟨show t G 12 (v r) = 0 by omega, show t G 12 (v (r+1)) = 0 by omega,
        show t G 12 (v (r+2)) = 0 by omega⟩
  · exact (margin g h (r+3)).trans (by rw [last, sub_zero])
  · simpa only [cycleWindow, Matrix.cons_val, last, sub_zero] using nextThree g h five r
  · simpa only [cycleWindow, Matrix.cons_val, add_assoc, one_add_one_eq_two] using adjacent g h (r+1)
  · simpa only [cycleWindow, Matrix.cons_val, add_assoc, show (1 : Fin k)+2 = 3 by norm_num, last, sub_zero] using
      nextTwo g h five (r+1)
  · simpa only [cycleWindow, Matrix.cons_val, add_assoc, show (2 : Fin k)+1 = 3 by norm_num] using adjacent g h (r+2)

-- Use a single row-major order for the joint action preserving the pins.
-- Taking all group elements includes both factors and every within-block swap.
theorem block_row_and_aut_lex_exists {Γ α β : Type} [Group Γ] [Fintype Γ]
    [MulAction Γ α] [LinearOrder β] (score : α → β) (x : α) :
    ∃ g : Γ, ∀ h : Γ, score (h • (g • x)) ≤ score (g • x) := by
  obtain ⟨g,_,mx⟩ := exists_max_image univ (fun g : Γ => score (g • x)) univ_nonempty
  exact ⟨g, fun h => by rw [← mul_smul]; exact mx (h*g) (mem_univ _)⟩

end SATReductions
