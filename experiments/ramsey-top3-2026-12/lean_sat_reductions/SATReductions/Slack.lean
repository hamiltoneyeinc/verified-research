import SATReductions.Core
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def t (G : Fin n → Fin n → Prop) (D : ℤ) (i : Fin n) := D - deg G i
def T (G : Fin n → Fin n → Prop) (D : ℤ) := ∑ i, t G D i
def Q (G : Fin n → Fin n → Prop) (D : ℤ) := ∑ i, t G D i ^ 2
def S (G : Fin n → Fin n → Prop) (D : ℤ) (i) := ∑ j ∈ H G i, t G D j
-- K = 2D − n + s + 1 converts the blue book bound to a bound on c.
def E (G : Fin n → Fin n → Prop) (D K : ℤ) (i j) :=
  if i = j then 0 else (if G i j then 2 else K - t G D i - t G D j) - c G i j
def w (G : Fin n → Fin n → Prop) (D K : ℤ) (i) := ∑ j, E G D K i j
def W (G : Fin n → Fin n → Prop) (D K : ℤ) := ∑ i, w G D K i
def AtMost (G : Fin n → Fin n → Prop) (D : ℤ) := ∀ i, deg G i ≤ D

variable {D K : ℤ} (g : BookFree n 3 s G)
theorem tpos (m : AtMost G D) (i) : 0 ≤ t G D i := sub_nonneg.mpr (m i)
theorem convex (a q : ℤ) : 0 ≤ (a-q)*(a-q-1) := by
  by_cases h : a ≤ q
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact mul_nonneg (by omega) (by omega)
theorem integer_convexity {α : Type} (L : Finset α) (f : α → ℤ) (q : ℤ) :
    0 ≤ ∑ i ∈ L, (f i - q)*(f i - q - 1) := sum_nonneg fun _ _ => convex _ _
theorem tq (G : Fin n → Fin n → Prop) (D) : T G D ≤ Q G D :=
  sum_le_sum fun i _ => by nlinarith [convex (t G D i) 0]

include g
theorem Esafe (hk : K = 2*D - n + s + 1) (i j) : 0 ≤ E G D K i j := by
  unfold E t
  split
  · exact le_rfl
  next h =>
    split
    next a => have := g.red a; omega
    next b => have := cap g h b; omega

theorem wsafe (hk : K = 2*D - n + s + 1) (i) : 0 ≤ w G D K i :=
  sum_nonneg fun j _ => Esafe g hk i j
theorem Wsafe (hk : K = 2*D - n + s + 1) : 0 ≤ W G D K :=
  sum_nonneg fun i _ => wsafe g hk i

theorem localT (m : AtMost G D) (i) : S G D i + t G D i ≤ T G D := by
  unfold S T
  rw [splitSum g i]
  have z : 0 ≤ ∑ j ∈ B G i, t G D j := sum_nonneg fun j _ => tpos m j
  omega

theorem col (i) : ∑ j, A G j i = deg G i := sum_congr rfl fun _ _ => flipA g _ _
theorem sumC (D : ℤ) (i) : ∑ j, c G i j = D * deg G i - S G D i := by
  unfold c S
  rw [sum_comm, sumH]
  simp_rw [← mul_sum, col g]
  unfold t
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold deg
  ring

theorem row (D K : ℤ) (i) :
    w G D K i = (n-1 : ℤ)*(K-t G D i) + t G D i - T G D +
      (3-K+t G D i-D)*(D-t G D i) + 2*S G D i := by
  have aux (j) : E G D K i j =
      K-t G D i-t G D j-c G i j + A G i j*(2-K+t G D i) + A G i j*t G D j -
      (if j = i then K-2*t G D i-deg G i else 0) := by
    by_cases h : i = j
    · subst j; simp [E, diag, zero (g.loop i)]; ring
    by_cases a : G i j <;> simp [E,h,Ne.symm h,a,A]; ring
  unfold w
  simp_rw [aux]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, ← sum_mul, sumC g D]
  rw [← sumH G i (t G D)]
  unfold S T t deg
  ring

theorem sumS (D : ℤ) : ∑ i, S G D i = D*T G D - Q G D := by
  simp only [S,sumH]
  rw [sum_comm]
  simp_rw [← sum_mul, col g]
  unfold T Q
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold t; ring

theorem total {a b : ℤ}
    (h : ∀ i, w G D K i = a - b*t G D i - t G D i^2 - T G D + 2*S G D i) :
    W G D K = n*a - (b+n-2*D)*T G D - 3*Q G D := by
  unfold W
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, sumS g]
  unfold Q T
  ring

omit g

section
variable {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R)
include h
theorem row314 (i) : w R 11 5 i =
    12 - 6*t R 11 i - t R 11 i^2 - T R 11 + 2*S R 11 i := by
  rw [row h]
  push_cast
  ring
theorem total314 : W R 11 5 = 384 - 16*T R 11 - 3*Q R 11 ∧ 0 ≤ W R 11 5 := by
  exact ⟨by rw [total h (row314 h)]; push_cast; ring, Wsafe h (by decide)⟩
end

section
variable {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R)
include h
theorem row315 (i) : w R 12 6 i =
    18 - 5*t R 12 i - t R 12 i^2 - T R 12 + 2*S R 12 i := by
  rw [row h]
  push_cast
  ring
theorem total315 : W R 12 6 = 612 - 15*T R 12 - 3*Q R 12 ∧ 0 ≤ W R 12 6 := by
  exact ⟨by rw [total h (row315 h)]; push_cast; ring, Wsafe h (by decide)⟩
end

section
variable {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R)
include h
theorem rowsmall (i) : w R 11 4 i =
    0 - 9*t R 11 i - t R 11 i^2 - T R 11 + 2*S R 11 i := by
  rw [row h]
  push_cast
  ring
theorem totalsmall : W R 11 4 = 0 - 21*T R 11 - 3*Q R 11 ∧ 0 ≤ W R 11 4 := by
  exact ⟨by rw [total h (rowsmall h)]; push_cast; ring, Wsafe h (by decide)⟩
end

theorem low314 {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) (m : AtMost R 11) :
    T R 11 ≤ 20 ∧ (∀ i, t R 11 i ≤ 2) ∧ ∃ i, deg R i = 11 := by
  have ht : T R 11 ≤ 20 := by
    have := total314 h
    have := tq R 11
    omega
  refine ⟨ht, fun i => ?_, ?_⟩
  · have a := wsafe (D:=11) (K:=5) h (by decide) i
    rw [row314 h] at a
    by_contra! e
    nlinarith [localT h m i]
  · by_contra! e
    have z : ∑ _i : Fin 32, (1:ℤ) ≤ T R 11 := sum_le_sum fun i _ => by
      have := m i
      specialize e i
      unfold t
      omega
    norm_num at z
    omega

theorem b315_d12_excl_t4 {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R)
    (m : AtMost R 12) (i) : t R 12 i ≠ 4 := by
  intro e
  have a := wsafe (D:=12) (K:=6) h (by decide) i
  rw [row315 h, e] at a
  have b := localT h m i
  rw [e] at b
  have size := sizeH R i
  have di : deg R i = 8 := by unfold t at e; omega
  -- The eight neighbors pay at least 5S − 48 in Q, even for integral deficits.
  have q : ∑ j ∈ H R i, (5*t R 12 j - 6) ≤ ∑ j ∈ H R i, t R 12 j ^ 2 :=
    sum_le_sum fun j _ => by nlinarith [convex (t R 12 j) 2]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, size, di] at q
  have out : ∑ j ∈ B R i, t R 12 j ≤ ∑ j ∈ B R i, t R 12 j ^ 2 :=
    sum_le_sum fun j _ => by nlinarith [convex (t R 12 j) 0]
  have z := total315 h
  unfold Q T at z
  rw [splitSum h i (fun j => t R 12 j ^ 2), splitSum h i (t R 12), e] at z
  have out0 : 0 ≤ ∑ j ∈ B R i, t R 12 j := sum_nonneg fun j _ => tpos m j
  unfold S at a b
  omega

theorem low315 {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R)
    (m : AtMost R 12) : (∀ i, t R 12 i ≤ 3) ∧
      ∀ i, ∀ j ∈ B R i, c R i j ≤ 6 := by
  constructor
  · intro i
    have ht := total315 h
    have := tq R 12
    have z : T R 12 ≤ 34 := by omega
    have a := wsafe (D:=12) (K:=6) h (by decide) i
    rw [row315 h] at a
    have y := b315_d12_excl_t4 h m i
    by_contra! e
    have eb : 5 ≤ t R 12 i := by omega
    nlinarith [localT h m i]
  · intro i j hj
    obtain ⟨e,b⟩ := memB.mp hj
    have := cap h e b
    have := m i
    have := m j
    omega
