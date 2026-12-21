import SATReductions.Moments
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) (m : AtMost R 11)
    {u v x : Fin 32}

def Low (R : Fin 32 → Fin 32 → Prop) (d : ℤ) := univ.filter fun i => deg R i = d
def Floor (R : Fin 32 → Fin 32 → Prop) (d : ℤ) := ∀ i, d ≤ deg R i
def MinimumK (R : Fin 32 → Fin 32 → Prop) (u) :=
  deg R u = 10 ∧ ∀ i ∈ Low R 10, count R (Low R 10) u ≤ count R (Low R 10) i
@[simp] theorem lowMem {d} : u ∈ Low R d ↔ deg R u = d := by simp [Low]
def F (a b : ℤ) := (a / b) * (a + a % b - b)
theorem convexF {α : Type} (L : Finset α) (f : α → ℤ) :
    F (∑ i ∈ L, f i) L.card ≤ ∑ i ∈ L, f i*(f i-1) := by
  let a := ∑ i ∈ L, f i
  let b := (L.card:ℤ)
  have e : F a b = 2*(a/b)*a - b*((a/b)*(a/b+1)) := by
    unfold F
    rw [Int.emod_def]
    ring
  exact e.le.trans (tangent L f (a/b))

theorem sumLow {α : Type} (L : Finset α) (f : α → ℤ) {a : ℤ}
    (l : ∀ i ∈ L, a ≤ f i) : L.card*a ≤ ∑ i ∈ L, f i := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (f:=fun _ => a) (g:=f) l)

def Table (a b : ℤ) :=
  (a=2 ∧ b≤2) ∨ (a=4 ∧ b≤12) ∨ (a=6 ∧ b≤18) ∨ (a=8 ∧ b≤28) ∨
  (a=10 ∧ b≤40) ∨ (a=12 ∧ b≤52)

theorem tableArithmetic (a b : ℤ) (p : 0 < a) (t : a ≤ 20) (e : 2 ∣ a) (d : 2 ∣ b)
    (lo : a*(a/2-2) ≤ b)
    (all : ∀ q r : ℤ, 2*q*b - a*(q*(q+1)) +
        (2*r*(10*a-b) - (32-a)*(r*(r+1))) ≤ 3*a*(a-1)-b) :
    Table a b := by
  have cases : a=2 ∨ a=4 ∨ a=6 ∨ a=8 ∨ a=10 ∨ a=12 ∨ a=14 ∨ a=16 ∨ a=18 ∨ a=20 := by omega
  unfold Table
  rcases cases with h|h|h|h|h|h|h|h|h|h <;> subst a
  · specialize all 2 0; norm_num at lo all ⊢; omega
  · specialize all 3 0; norm_num at lo all ⊢; omega
  · specialize all 3 1; norm_num at lo all ⊢; omega
  · specialize all 3 2; norm_num at lo all ⊢; omega
  · specialize all 4 2; norm_num at lo all ⊢; omega
  · specialize all 4 3; norm_num at lo all ⊢; omega
  · specialize all 5 3; norm_num at lo all ⊢; omega
  · specialize all 6 4; norm_num at lo all ⊢; omega
  · specialize all 7 3; norm_num at lo all ⊢; omega
  · specialize all 8 3; norm_num at lo all ⊢; omega

include h
theorem evenT : 2 ∣ T R 11 := by have := Teven h 11; omega

theorem pairBounds (L : Finset (Fin 32)) (d : ∀ i ∈ L, deg R i = 10) :
    let a := (L.card:ℤ)
    let b := z R L
    F b a + F (10*a-b) (32-a) ≤ 3*a*(a-1)-b ∧
    ∀ q r : ℤ, 2*q*b - a*(q*(q+1)) +
        (2*r*(10*a-b) - (32-a)*(r*(r+1))) ≤ 3*a*(a-1)-b := by
  obtain ⟨a,b⟩ := moments (K:=3) h d (by decide)
  have e : ∑ i ∈ Lᶜ, count R L i = 10*L.card-z R L := by
    rw [← sum_add_sum_compl L] at a
    unfold z
    linarith
  have k : ((Lᶜ : Finset (Fin 32)).card:ℤ) = 32 - L.card := by
    have := card_add_card_compl L
    rw [Fintype.card_fin] at this
    omega
  let f := count R L
  have total : ∑ i ∈ L, f i*(f i-1) + ∑ i ∈ Lᶜ, f i*(f i-1) ≤
      3*L.card*((L.card:ℤ)-1)-z R L := by
    rw [sum_add_sum_compl]
    simp only [f, mul_sub,mul_one,← sq,sum_sub_distrib]
    linarith
  constructor
  · have eq := convexF Lᶜ f
    unfold f at eq
    rw [k,e] at eq
    exact (add_le_add (convexF L f) eq).trans total
  intro q r
  have eq := tangent Lᶜ f r
  unfold f at eq
  rw [k,e] at eq
  exact (add_le_add (tangent L f q) eq).trans total

variable (lo : Floor R 10)
include m lo
omit h in
theorem binaryTen (f : Fin 32 → ℤ) :
    ∑ i, f i*t R 11 i = ∑ i ∈ Low R 10, f i := by
  rw [Low,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have := m i
  have := lo i
  unfold t
  split
  next e => rw [e]; ring
  next e => rw [show deg R i = 11 by omega]; ring

omit h in
theorem tenData : T R 11 = ((Low R 10).card:ℤ) ∧
    ∀ i, S R 11 i = count R (Low R 10) i := by
  constructor
  · simpa [T] using binaryTen m lo (fun _ => 1)
  intro i
  rw [S,sumH,binaryTen m lo]
  rfl
theorem tenRoot (du : deg R u = 10) :
    T R 11 / 2 - 2 ≤ count R (Low R 10) u ∧
    8 + T R 11 / 2 ≤ count R (Low R 10) u + edges R (H R u) := by
  have hp := paths (D:=11) (K:=5) h (by decide) u
  rw [row314 h, (tenData m lo).2] at hp
  unfold p t at hp
  rw [du] at hp
  have := evenT h
  omega

theorem tenTable (ex : ∃ i, deg R i = 10) :
    T R 11 ≤ 12 ∧ Table (T R 11) (z R (Low R 10)) := by
  let L := Low R 10
  have e := (tenData m lo).1
  obtain ⟨i,hi⟩ := ex
  have p := card_pos.mpr (show L.Nonempty from ⟨i, lowMem.mpr hi⟩)
  have b := pairBounds h L fun _ hi => lowMem.mp hi
  have l := sumLow L (count R L) (a:=T R 11 / 2 - 2) fun j hj =>
    (tenRoot h m lo (lowMem.mp hj)).1
  have ez : z R L = 2*edges R L := handshake h L
  change T R 11 = (L.card:ℤ) at e
  rw [← e] at l b
  have ht := tableArithmetic (T R 11) (z R L) (by omega) (low314 h m).1
    (evenT h) (by omega) l b.2
  exact ⟨by unfold Table at ht; omega,ht⟩

omit h m lo
-- The table is sharp for the integer constraints, without any graph existence claim.
def Feasible (a b : ℤ) := 0 < a ∧ a ≤ 20 ∧ 2 ∣ a ∧ 2 ∣ b ∧
  0 ≤ b ∧ b ≤ a*(a-1) ∧ a*(a/2-2) ≤ b ∧
  F b a + F (10*a-b) (32-a) ≤ 3*a*(a-1)-b

theorem supportF (a b p : ℤ) (hb : 0 < b) : 2*p*a - b*(p*(p+1)) ≤ F a b := by
  let q := a/b
  let r := a%b
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have lr : r < b := Int.emod_lt_of_pos _ hb
  have diff : 0 ≤ (q-p)*((q-p-1)*b+2*r) := by
    rcases lt_trichotomy q p with l|e|l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
    · rw [e]; simp
    exact mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) hb.le) (by omega))
  have eq : a = b*q+r := by unfold q r; rw [Int.emod_def]; ring
  change _ ≤ q*(a+r-b)
  rw [eq]
  linarith

theorem exactTable (a b : ℤ) : Table a b ↔ ∃ y, b ≤ y ∧ Feasible a y := by
  constructor
  · intro l
    rcases l with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
    · exact ⟨2,z,by unfold Feasible F; decide⟩
    · exact ⟨12,z,by unfold Feasible F; decide⟩
    · exact ⟨18,z,by unfold Feasible F; decide⟩
    · exact ⟨28,z,by unfold Feasible F; decide⟩
    · exact ⟨40,z,by unfold Feasible F; decide⟩
    · exact ⟨52,z,by unfold Feasible F; decide⟩
  rintro ⟨y,by',ha,la,e,d,_,_,lo,ub⟩
  have t := tableArithmetic a y ha la e d lo fun q r =>
    (add_le_add (supportF y a q ha) (supportF (10*a-y) (32-a) r (by omega))).trans ub
  unfold Table at *
  omega
