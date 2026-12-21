import SATReductions.Perimeter
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def count (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) (x) := ∑ i ∈ L, A G x i
def z (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) := ∑ i ∈ L, count G L i
def ClosedIn (G : Fin n → Fin n → Prop) (u) (L : Finset (Fin n)) :=
  L ⊆ H G u ∧ ∀ x ∈ H G u, x ∉ L → count G L x = 0

theorem count0 (G : Fin n → Fin n → Prop) (L x) : 0 ≤ count G L x :=
  sum_nonneg fun i _ => by have := bit G x i; omega
theorem countMono {L M : Finset (Fin n)} (a : L ⊆ M) (G : Fin n → Fin n → Prop) (x) :
    count G L x ≤ count G M x :=
  sum_le_sum_of_subset_of_nonneg a fun i _ _ => by have := bit G x i; omega
theorem countAll {L : Finset (Fin n)} (h : L ⊆ H G u) : count G L u = (L.card:ℤ) := by
  calc
    _ = ∑ _i ∈ L, (1:ℤ) := sum_congr rfl fun i hi => one (memH.mp (h hi))
    _ = _ := by simp

variable (g : BookFree n 3 s G)
include g
theorem swapCount (L M) : ∑ i ∈ L, count G M i = ∑ j ∈ M, count G L j := by
  unfold count
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => flipA g _ _
theorem firstMoment (L) : ∑ x, count G L x = ∑ i ∈ L, deg G i := swapCount g _ _
theorem secondMoment (L) :
    ∑ x, count G L x ^ 2 = ∑ i ∈ L, ∑ j ∈ L, c G i j := by
  unfold c count
  conv_rhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm (s:=L)]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum, ← sum_mul, sq]
  have a : ∑ i ∈ L, A G x i = ∑ i ∈ L, A G i x := sum_congr rfl fun _ _ => flipA g _ _
  rw [a]

theorem moments {L : Finset (Fin n)} {d K : ℤ} (h : ∀ i ∈ L, deg G i = d)
    (kb : K = 2*d - n + s + 1) :
    ∑ x, count G L x = L.card * d ∧
    ∑ x, count G L x ^ 2 ≤ L.card * d + K*L.card*((L.card:ℤ)-1) - (K-2)*z G L := by
  constructor
  · rw [firstMoment g, sum_congr rfl h,sum_const,nsmul_eq_mul]
  rw [secondMoment g]
  have rowBound (i) (hi : i ∈ L) :
      ∑ j ∈ L, c G i j ≤ d + K*((L.card:ℤ)-1) - (K-2)*count G L i := by
    have le : ∑ j ∈ L, c G i j ≤ ∑ j ∈ L,
        (K-(K-2)*A G i j + if j=i then d-K else 0) := by
      refine sum_le_sum fun j hj => ?_
      by_cases e : j = i
      · subst j; rw [diag,h i hi,zero (g.loop i),if_pos rfl]; omega
      rw [if_neg e]
      by_cases a : G i j
      · rw [one a]; have := g.red a; omega
      rw [zero a]
      have := cap g (Ne.symm e) a
      rw [h i hi,h j hj] at this
      omega
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq',
      if_pos hi] at le
    unfold count
    linarith
  have a := sum_le_sum rowBound
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a
  unfold z
  linarith

omit g
theorem tangent {α : Type} (L : Finset α) (f : α → ℤ) (q : ℤ) :
    2*q*(∑ i ∈ L, f i) - L.card*(q*(q+1)) ≤ ∑ i ∈ L, f i*(f i-1) := by
  have a : ∑ i ∈ L, (2*q*f i - q*(q+1)) ≤ ∑ i ∈ L, f i*(f i-1) :=
    sum_le_sum fun i _ => by nlinarith [convex (f i) q]
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a
theorem sqLower {α : Type} (L : Finset α) (f : α → ℤ) (q : ℤ) :
    (2*q+1)*(∑ i ∈ L, f i) - L.card*(q*(q+1)) ≤ ∑ i ∈ L, f i^2 := by
  have a : ∑ i ∈ L, ((2*q+1)*f i - q*(q+1)) ≤ ∑ i ∈ L, f i^2 :=
    sum_le_sum fun i _ => by nlinarith [convex (f i) q]
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a

section
variable {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) (r : Regular R 11)
    {u : Fin 32} {L : Finset (Fin 32)}
include h r
theorem componentMoments (cl : ClosedIn R u L) :
    ∑ x ∈ B R u, count R L x = L.card * 10 - z R L ∧
    ∑ x ∈ B R u, count R L x ^ 2 ≤
      L.card * 13 + 5*L.card*((L.card:ℤ)-1) - 6*z R L - (L.card:ℤ)^2 := by
  obtain ⟨a,b⟩ := moments (K:=5) h (fun i (_ : i ∈ L) => r i) (by decide)
  rw [splitSum h u,countAll cl.1, ← sum_subset cl.1 cl.2] at a
  rw [splitSum h u,countAll cl.1, ← sum_subset cl.1 (fun i hi d => by
    rw [cl.2 i hi d]; norm_num)] at b
  have l := sqLower L (count R L) 1
  unfold z at *
  constructor <;> linarith

theorem noC3P3 (cl : ClosedIn R u L) (size : L.card = 3) (ed : 2 ≤ edges R L) : False := by
  obtain ⟨a,b⟩ := componentMoments h r cl
  have l := sqLower (B R u) (count R L) 1
  rw [sizeB h,r u] at l
  have ez : z R L = 2*edges R L := handshake h L
  rw [size] at a b
  norm_num at a b l
  omega

theorem cycle5 (cl : ClosedIn R u L) (size : L.card = 5) (ed : edges R L = 5) :
    ∀ x ∈ B R u, count R L x = 2 := by
  obtain ⟨a,b⟩ := componentMoments h r cl
  have ez : z R L = 2*edges R L := handshake h L
  rw [size,ez,ed] at a b
  have le (x) (_ : x ∈ B R u) : 4*count R L x - 4 ≤ count R L x ^ 2 := by
    nlinarith [sq_nonneg (count R L x - 2)]
  have sum : ∑ x ∈ B R u, count R L x ^ 2 ≤ ∑ x ∈ B R u, (4*count R L x - 4) := by
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sizeB h,r u,a]
    norm_num at *
    omega
  intro x hx
  nlinarith [tight le sum x hx]
end
