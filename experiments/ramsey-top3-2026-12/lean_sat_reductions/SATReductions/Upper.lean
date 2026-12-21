import SATReductions.Triangles
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

theorem prodPos (G : Fin n → Fin n → Prop) (i j k) : 0 ≤ A G i k * A G j k := by
  rcases bit G i k with a|a <;> rcases bit G j k with b|b <;> simp [a,b]
theorem lcPos (G : Fin n → Fin n → Prop) (L i j) : 0 ≤ localC G L i j :=
  sum_nonneg fun k _ => prodPos G i j k
theorem hit {L : Finset (Fin n)} {i j k} (h : k ∈ L) (a : G i k) (b : G j k) :
    1 ≤ localC G L i j := by
  simpa only [one a, one b,mul_one,localC] using
    (single (f:=fun k => A G i k * A G j k) (fun k _ => prodPos G i j k) h)

variable (g : BookFree n 3 s G)
include g
theorem blueLocal {i j} (h : i ≠ j) (b : ¬G i j) (L : Finset (Fin n)) :
    (L.card:ℤ) - ∑ k ∈ L, A G i k - ∑ k ∈ L, A G j k + localC G L i j ≤ (s:ℤ)+1 := by
  have t := g.bound h b
  unfold blue at t
  rw [sum_sub_distrib, sum_sub_distrib] at t
  simp only [sum_ite_eq',mem_univ,if_true] at t
  have a : ∑ k ∈ L, (1-A G i k)*(1-A G j k) ≤ ∑ k, (1-A G i k)*(1-A G j k) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ L) fun k _ _ => ?_
    have := bit G i k
    have := bit G j k
    exact mul_nonneg (by omega) (by omega)
  have e : ∑ k ∈ L, (1-A G i k)*(1-A G j k) ≤ (s:ℤ)+1 := by omega
  simp only [sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  unfold localC
  linarith

theorem upper (hs : 3 ≤ s) (modulus : ¬ (3:ℤ) ∣ (s:ℤ)+5) (u) : deg G u ≤ (s:ℤ)+4 := by
  by_contra! big
  have pair {i j} (hi : i ∈ H G u) (hj : j ∈ H G u) (d : i ≠ j) (b : ¬G i j) :
      deg G u = (s:ℤ)+5 ∧ c G u i = 2 ∧ localC G (H G u) i j = 0 := by
    have e := blueLocal g d b (H G u)
    rw [sizeH,common,common] at e
    have := g.red (memH.mp hi)
    have := g.red (memH.mp hj)
    have := lcPos G (H G u) i j
    omega
  have reg (i) (hi : i ∈ H G u) : deg G u = (s:ℤ)+5 ∧ c G u i = 2 := by
    by_cases h : ∃ j ∈ H G u, i ≠ j ∧ ¬G i j
    · obtain ⟨j,hj,d,b⟩ := h
      exact ⟨(pair hi hj d b).1,(pair hi hj d b).2.1⟩
    have a : ∑ j ∈ H G u, ((1:ℤ) - if j=i then 1 else 0) ≤ ∑ j ∈ H G u, A G i j := by
      refine sum_le_sum fun j hj => ?_
      by_cases d : i = j
      · subst j; simp [zero (g.loop i)]
      have b : G i j := Classical.byContradiction fun b => h ⟨j,hj,d,b⟩
      simp [one b,Ne.symm d]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sizeH,common] at a
    simp [hi] at a
    have := g.red (memH.mp hi)
    omega
  have equal (i) (hi : i ∈ H G u) (j) (hj : j ∈ H G u) (a : G i j) :
      localC G (H G u) i j = 1 := by
    have e : ∑ k ∈ H G u, A G i k =
        ∑ k ∈ H G u, (A G i k*A G j k + if k=j then 1 else 0) := by
      refine sum_congr rfl fun k hk => ?_
      by_cases d : k = j
      · subst k; simp [one a,zero (g.loop j)]
      by_cases b : G i k
      · have r : G k j := by
          by_contra r
          have := hit hi (g.sym b) (g.sym a)
          rw [(pair hk hj d r).2.2] at this
          omega
        simp [one (g.sym r),d]
      simp [zero b,d]
    rw [common,sum_add_distrib, (reg i hi).2] at e
    simp [hj] at e
    unfold localC
    omega
  have e : trace3 G (H G u) = deg G u * 2 := by
    rw [traceLocal g,← sizeH,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [← (reg i hi).2,← common]
    refine sum_congr rfl fun j hj => ?_
    by_cases a : G i j
    · rw [equal i hi j hj a,mul_one]
    simp [zero a]
  have pos : 0 < (H G u).card := by have := sizeH G u; omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have d := three g (H G u)
  rw [e,(reg i hi).1] at d
  omega

omit g
theorem upper314 {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) :
    AtMost R 18 := upper h (by decide) (by decide)
theorem upper315 {R : Fin 34 → Fin 34 → Prop} (h : BookFree 34 3 15 R) :
    AtMost R 19 := upper h (by decide) (by decide)
