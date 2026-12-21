import SATReductions.Slack
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def edges (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) :=
  ∑ i ∈ L, ∑ j ∈ L, if i < j then A G i j else 0
def p (G : Fin n → Fin n → Prop) (i) := deg G i - edges G (H G i)
def tri (G : Fin n → Fin n → Prop) (i j k) := A G i j * A G j k * A G k i
def trace3 (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) :=
  ∑ i ∈ L, ∑ j ∈ L, ∑ k ∈ L, tri G i j k
def localC (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) (i j) :=
  ∑ k ∈ L, A G i k * A G j k
variable (g : BookFree n 3 s G)
include g
theorem handshake (L) :
    ∑ i ∈ L, ∑ j ∈ L, A G i j = 2 * edges G L := by
  unfold edges
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with l|e|l
  · simp [l,not_lt.mpr l.le]
  · subst j; simp [zero (g.loop i)]
  · simp [l,not_lt.mpr l.le,flipA g i j]

theorem localEdges (i) :
    ∑ j ∈ H G i, c G i j = 2 * edges G (H G i) := by
  simp_rw [← common, handshake g]
theorem Teven (D) : 2 ∣ T G D + n * D := by
  unfold T t deg
  rw [sum_sub_distrib, handshake g, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨n*D-edges G univ, by ring⟩

omit g in
theorem rotate (L : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℤ) :
    ∑ i ∈ L, ∑ j ∈ L, ∑ k ∈ L, f i j k = ∑ i ∈ L, ∑ j ∈ L, ∑ k ∈ L, f j k i := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem three (L) : 3 ∣ trace3 G L := by
  let f := fun i j k => if i < j ∧ i < k then tri G i j k else 0
  have a (i j k) : tri G i j k = f i j k + f j k i + f k i j := by
    have r : tri G j k i = tri G i j k := by unfold tri; ring
    have t : tri G k i j = tri G i j k := by unfold tri; ring
    by_cases e : i = j
    · subst j; simp [f,tri,zero (g.loop i)]
    by_cases d : j = k
    · subst k; simp [f,tri,zero (g.loop j)]
    by_cases b : k = i
    · subst k; simp [f,tri,zero (g.loop i)]
    simp only [f,r,t]
    split_ifs <;> omega
  refine ⟨∑ i ∈ L, ∑ j ∈ L, ∑ k ∈ L, f i j k, ?_⟩
  unfold trace3
  simp only [a,sum_add_distrib]
  rw [← rotate L (fun i j k => f j k i), ← rotate L f]
  ring

theorem traceLocal (L) :
    trace3 G L = ∑ i ∈ L, ∑ j ∈ L, A G i j * localC G L i j := by
  unfold trace3 localC
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by unfold tri; rw [flipA g k i]; ring
theorem traceEdges : trace3 G univ = 2 * ∑ i, edges G (H G i) := by
  rw [traceLocal g, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← localEdges g, sumH]; rfl
theorem mod3 : 3 ∣ ∑ i, edges G (H G i) := by
  have h := three g univ
  rw [traceEdges g] at h
  omega

theorem six : 6 ∣ ∑ i, ∑ j ∈ H G i, c G i j := by
  simp_rw [localEdges g, ← mul_sum]
  have := mod3 g
  omega

theorem paths {D K : ℤ} (hk : K = 2*D - (n:ℤ) + s + 1) (i) :
    0 ≤ p G i ∧ 2 * p G i ≤ w G D K i := by
  have r : ∑ j ∈ H G i, E G D K i j = 2 * p G i := by
    calc
      _ = ∑ j ∈ H G i, (2 - c G i j) := by
        refine sum_congr rfl fun j hj => ?_
        have h := memH.mp hj
        simp [E,h,ne g h]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sizeH, localEdges g]
        unfold p
        ring
  have l : 0 ≤ ∑ j ∈ H G i, E G D K i j := sum_nonneg fun j _ => Esafe g hk i j
  have b : 0 ≤ ∑ j ∈ B G i, E G D K i j := sum_nonneg fun j _ => Esafe g hk i j
  unfold w
  rw [splitSum g i]
  have := Esafe g hk i i
  omega

omit g
def Regular (G : Fin n → Fin n → Prop) (D : ℤ) := ∀ i, deg G i = D
theorem saturation315 {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R)
    (m : AtMost R 11) : W R 11 4 = 0 ∧ Regular R 11 ∧
    (∀ i j, R i j → c R i j = 2) ∧ (∑ i, ∑ j ∈ H R i, c R i j) = 748 := by
  have a := totalsmall h
  have b : 0 ≤ T R 11 := sum_nonneg fun i _ => tpos m i
  have := tq R 11
  have reg (i) : deg R i = 11 := by
    have z : t R 11 i ≤ T R 11 := single (fun j _ => tpos m j) (mem_univ i)
    have := m i
    unfold t at z
    omega
  have wz : W R 11 4 = 0 := by omega
  have eq (i j) (r : R i j) : c R i j = 2 := by
    have le : E R 11 4 i j ≤ w R 11 4 i :=
      single (fun k _ => Esafe h (by decide) i k) (mem_univ j)
    have ub : w R 11 4 i ≤ W R 11 4 :=
      single (fun k _ => wsafe h (by decide) k) (mem_univ i)
    rw [E,if_neg (ne h r),if_pos r] at le
    have := h.red r
    omega
  refine ⟨wz,reg,eq,?_⟩
  have allc (i) : ∑ j ∈ H R i, c R i j = 22 := by
    rw [sum_congr rfl (fun j hj => eq i j (memH.mp hj)),sum_const,nsmul_eq_mul,sizeH,reg]
    decide
  rw [sum_congr rfl (fun i _ => allc i),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  decide

theorem lower315 {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R) :
    ¬ AtMost R 11 := by
  intro m
  have d := six h
  rw [(saturation315 h m).2.2.2] at d
  omega

theorem regularRoot {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R)
    (r : Regular R 11) : ∃ i, edges R (H R i) % 3 ≠ 1 ∧
      (p R i = 0 ∨ p R i = 2 ∨ p R i = 3 ∨ p R i = 5 ∨ p R i = 6) := by
  have ex : ∃ i, edges R (H R i) % 3 ≠ 1 := by
    by_contra! e
    have a : 3 ∣ ∑ i, (edges R (H R i) - 1) :=
      dvd_sum fun i _ => by specialize e i; omega
    rw [sum_sub_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    have := mod3 h
    omega
  obtain ⟨i,hi⟩ := ex
  have z := paths (D:=11) (K:=5) h (by decide) i
  rw [row314 h] at z
  simp [T,S,t,r _] at z
  refine ⟨i,hi,?_⟩
  unfold p at *
  have := r i
  omega
