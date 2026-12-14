import SpectralCost.CarryRefinement

noncomputable section
namespace SpectralCost
open ArithmeticFunction Real Filter Topology

def muOver (n : ℕ) := (moebius n:ℝ)/n

theorem G_slope_formula (k : ℕ) :
    G_slope k = 2 * ∑ n ∈ Finset.Ioc (k/2) k, (moebius n:ℝ)/n -
      ∑ n ∈ Finset.Ioc (k/4) (k/2), (moebius n:ℝ)/n := by
  have he (a b : ℕ) (hb : b ≤ k) :
      ∑ n ∈ Finset.Ioc a b, muOver n =
        ∑ n ∈ Finset.Icc 1 (k+1), if a < n ∧ n ≤ b then muOver n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  change G_slope k = 2 * ∑ n ∈ Finset.Ioc (k/2) k, muOver n -
    ∑ n ∈ Finset.Ioc (k/4) (k/2), muOver n
  rw [slope_sum, he _ _ le_rfl, he _ _ (by omega), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold slopeTerm muOver
  split_ifs <;> first | omega | ring

def M (n : ℕ) := ∑ j ∈ Finset.range (n+1), (moebius j:ℝ)

lemma M_eq (n : ℕ) : M n = ∑ j ∈ Finset.Icc 1 n, (moebius j:ℝ) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) by ext; simp, Finset.sum_Ico_eq_sub _ (by omega)]
  simp [M]

lemma M_succ (n : ℕ) : M (n+1) = M n + (moebius (n+1):ℝ) := Finset.sum_range_succ _ _

def MertensBound (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |M n| ≤ C * (n:ℝ)^(θ+η)

lemma mertens_nonneg {θ : ℝ} (h : MertensBound θ) : 0 ≤ θ := by
  by_contra! hθ
  obtain ⟨C,hC,hb⟩ := h (-θ/2) (by linarith)
  have he := (tendsto_rpow_neg_atTop (by linarith : 0 < -(θ+ -θ/2))).const_mul C
  rw [mul_zero] at he
  obtain ⟨r,hr⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨N,hN⟩ := exists_nat_gt r
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N+2)
  have small (m : ℕ) (hm : N+1 ≤ m) : |M m| < 1/2 := by
    have e := hr m (hN.le.trans (by exact_mod_cast (show N ≤ m by omega)))
    simp only [neg_neg] at e
    exact (hb _ (by omega)).trans_lt e
  have h1 := abs_lt.mp (small p (by omega))
  have h2 := abs_lt.mp (small (p-1) (by omega))
  have e := M_succ (p-1)
  rw [Nat.sub_add_cancel (by omega), moebius_apply_prime hpr] at e
  push_cast at e
  linarith

/-- Abel summation with the endpoint term retained in the induction invariant. -/
lemma abel_bound {a b : ℕ} (hab : a ≤ b) {A : ℝ} (_ha : 0 ≤ A)
    (h : ∀ i ≤ b, |M i| ≤ A) :
    |∑ n ∈ Finset.Ioc a b, muOver n| ≤ 2*A/((a:ℝ)+1) := by
  let S (n : ℕ) := ∑ i ∈ Finset.Ioc a n, muOver i
  have inv (n : ℕ) (hn : a ≤ n) (hn' : n ≤ b) :
      |S n - M n/((n:ℝ)+1)| ≤ 2*A/(a+1) - A/(n+1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [S, Finset.Ioc_self, Finset.sum_empty, zero_sub, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < (a:ℝ)+1)]
      exact (div_le_div_of_nonneg_right (h a hn') (by positivity : 0 ≤ (a:ℝ)+1)).trans_eq (by ring)
    | succ n hn ih =>
      have he : S (n+1) = S n + (moebius (n+1):ℝ)/((n:ℝ)+1) := by
        have eq (m : ℕ) : Finset.Ioc a m = Finset.Icc (a+1) m := by ext; simp
        simp only [S, eq, Finset.sum_Icc_succ_top (show a+1 ≤ n+1 by omega), muOver, Nat.cast_succ]
      have hw : 0 ≤ 1/((n:ℝ)+1) - 1/(↑(n+1)+1:ℝ) := by
        apply sub_nonneg.mpr; push_cast; gcongr; linarith
      have es : S (n+1) - M (n+1)/(↑(n+1)+1:ℝ) =
          S n - M n/((n:ℝ)+1) + M (n+1)*(1/((n:ℝ)+1)-1/(↑(n+1)+1:ℝ)) := by
        rw [he, M_succ]; ring
      rw [es]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hw]
      exact (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_right (h _ hn') hw)).trans_eq (by ring)
  have e := inv b hab le_rfl
  have hm := div_le_div_of_nonneg_right (h b le_rfl) (by positivity : 0 ≤ (b:ℝ)+1)
  change |S b| ≤ _
  rw [← sub_add_cancel (S b) (M b/((b:ℝ)+1))]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (by positivity : 0 < (b:ℝ)+1)]
  linarith

lemma slope_bound {T k : ℕ} (hk : 1 ≤ k) (ht : k ≤ T) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i ≤ T, |M i| ≤ A) : |G_slope k| ≤ 16*A * (1/(k:ℝ)) := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b ≤ T) (hk' : k ≤ 4*(a+1)) :
      |∑ n ∈ Finset.Ioc a b, muOver n| ≤ 8*A/k := by
    refine (abel_bound hab ha (fun i hi => h i (hi.trans hb))).trans ?_
    have he : (k:ℝ) ≤ 4*(a+1) := by exact_mod_cast hk'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hu : |∑ n ∈ Finset.Ioc (k/2) k, muOver n| ≤ 4*A/k := by
    refine (abel_bound (by omega : k/2 ≤ k) ha (fun i hi => h i (hi.trans ht))).trans ?_
    have he : (k:ℝ) ≤ 2*(↑(k/2:ℕ)+1) := by exact_mod_cast (show k ≤ 2*(k/2+1) by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hv := aux (k/4) (k/2) (by omega) (by omega) (by omega)
  rw [G_slope_formula]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hv).trans_eq (by ring)

lemma H_log {n : ℕ} (hn : 1 ≤ n) : H n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [H]
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by positivity
    have e := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
    rw [Real.log_div hp.ne' (by positivity),
      show (n:ℝ)/(n+1)-1 = -(1/(n+1)) by field_simp; ring] at e
    unfold H at *
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith

theorem variation_power_bound {θ : ℝ} (h : MertensBound θ) (η : ℝ) (hη : 0 < η) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ T : ℕ, 4 ≤ T → V T ≤ C' * (T:ℝ)^(θ+η) := by
  have hθ := mertens_nonneg h
  have hh : 0 < η/2 := by positivity
  obtain ⟨C,hC,hb⟩ := h _ hh
  refine ⟨16*C*(1+1/(η/2)), by positivity, ?_⟩
  intro T ht
  have hp : (0:ℝ) < T := by positivity
  let A := C * (T:ℝ)^(θ+η/2)
  have ha : 0 < A := by unfold A; positivity
  have hu (i : ℕ) (hi : i ≤ T) : |M i| ≤ A := by
    by_cases h0 : i = 0
    · simpa [h0, M] using ha.le
    exact (hb i (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hi) (by positivity)) hC.le)
  have he : H T ≤ (1+1/(η/2))*(T:ℝ)^(η/2) := by
    apply (H_log (by omega)).trans
    have h1 := Real.one_le_rpow (show (1:ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega)) hh.le
    exact (add_le_add h1 (Real.log_le_rpow_div hp.le hh)).trans_eq (by ring)
  rw [V_eq]
  calc
    _ ≤ ∑ k ∈ Finset.Ico 1 T, 16*A*(1/(k:ℝ)) :=
      Finset.sum_le_sum fun k hk => slope_bound (Finset.mem_Ico.mp hk).1
        (Finset.mem_Ico.mp hk).2.le ha.le hu
    _ ≤ 16*A*H T := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (by intros; positivity))
        (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*A)).trans_eq (by
      unfold A
      rw [show θ+η = θ+η/2 + η/2 by ring, Real.rpow_add hp (θ+η/2)]
      ring)


def E_K (X : ℝ) := ⨅ d : Cert, d.eps + d.K / X
def E_B (X : ℝ) := ⨅ d : Cert, d.eps + d.B / X

local instance : Nonempty Cert := ⟨c_T 4 le_rfl⟩

lemma B_cost_bdd {X : ℝ} (hx : 0 < X) :
    BddBelow (Set.range (fun d : Cert => d.eps + d.B / X)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact add_nonneg d.eps_bounds.1 (div_nonneg (d.K_nonneg.trans d.K_le_B) hx.le)

lemma K_cost_bdd {X : ℝ} (hx : 0 < X) :
    BddBelow (Set.range (fun d : Cert => d.eps + d.K / X)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact add_nonneg d.eps_bounds.1 (div_nonneg d.K_nonneg hx.le)

theorem E_K_le_E_B {X : ℝ} (hx : 0 < X) : E_K X ≤ E_B X :=
  le_ciInf fun d => (ciInf_le (K_cost_bdd hx) d).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right d.K_le_B hx.le))

theorem zero_lower_bound (ρ : ℂ) (h : 0 < ρ.re) (h' : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℝ, 0 < X → c₀ * X^(ρ.re-1) ≤ E_K X := by
  refine ⟨‖transform g ρ‖ * (ρ.re/(1-ρ.re))^(1-ρ.re), ?_, fun X hx =>
    le_ciInf (fun d => theorem1_variational_lower_bound d ρ h h' hz X hx)⟩
  exact mul_pos (norm_pos_iff.mpr (mellin_g_neg_ne_zero _ h h'))
    (Real.rpow_pos_of_pos (div_pos h (sub_pos.mpr h')) _)

theorem critical_line_bound (ρ : ℂ) (h : ρ.re = 1/2) (hz : riemannZeta ρ = 0)
    (X : ℝ) (hx : 0 < X) :
    (∀ d : Cert, ‖transform g ρ‖^2 / 4 ≤ d.eps*d.K) ∧
    ‖transform g ρ‖ * X^(-(1/2:ℝ)) ≤ E_K X := by
  have he (d : Cert) := theorem1_spectral_lower_bound d ρ (by rw [h]; norm_num)
    (by rw [h]; norm_num) hz
  simp only [h] at he
  have hh (d : Cert) := half_cost d.eps_bounds.1 d.K_nonneg hx (norm_nonneg _) (he d)
  exact ⟨fun d => (hh d).1, le_ciInf fun d => (hh d).2⟩

theorem E_B_power_bound {θ : ℝ} (h : MertensBound θ) (η : ℝ) (hη : 0 < η) :
    ∃ C'' : ℝ, 0 < C'' ∧ ∀ X : ℝ, 4 ≤ X → E_B X ≤ C'' * X^(θ-1+η) := by
  obtain ⟨C,hC,hb⟩ := variation_power_bound h η hη
  have hθ := mertens_nonneg h
  let A := 2+9/2*Real.log 2
  have hA : 0 < A := by unfold A; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  refine ⟨(2*A+10)*C, by positivity, ?_⟩
  intro X hx
  have hx0 : 0 < X := by linarith
  let T := ⌊X⌋₊
  have ht : 4 ≤ T := (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have he : X ≤ 2*(T:ℝ) := by
    have h1 : (4:ℝ) ≤ T := by exact_mod_cast ht
    have h2 : X < (T:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hv : V T ≤ C * X^(θ+η) := (hb _ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0.le) (by positivity)) hC.le)
  have hn := V_nonneg T
  have ht0 : (0:ℝ) < T := by positivity
  calc
    _ ≤ _ := ciInf_le (B_cost_bdd hx0) (c_T_carry T ht)
    _ ≤ A*V T/T + 10*V T/X := add_le_add (carry_eps_le ht)
      (div_le_div_of_nonneg_right (carry_B_le ht) hx0.le)
    _ ≤ A*V T/(X/2) + 10*V T/X := add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) le_rfl
    _ = (2*A+10)*V T/X := by ring
    _ ≤ (2*A+10)*(C * X^(θ+η))/X := by gcongr
    _ = _ := by rw [show θ-1+η = θ+η-1 by ring, Real.rpow_sub_one hx0.ne']; ring


theorem theorem3_conditional {θ : ℝ}
    (hm : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n:ℝ)| ≤ C * x^(θ+η)) :
    (∀ η : ℝ, 0 < η → ∃ C' : ℝ, 0 < C' ∧ ∀ T : ℕ, 4 ≤ T → V T ≤ C' * (T:ℝ)^(θ+η)) ∧
    (∀ η : ℝ, 0 < η → ∃ C'' : ℝ, 0 < C'' ∧ ∀ X : ℝ, 4 ≤ X → E_B X ≤ C'' * X^(θ-1+η)) := by
  have h : MertensBound θ := by
    intro η hη
    obtain ⟨C,hC,hb⟩ := hm η hη
    refine ⟨C,hC,fun n hn => ?_⟩
    rw [M_eq]
    simpa only [Nat.floor_natCast] using hb n (by exact_mod_cast hn)
  exact ⟨variation_power_bound h, E_B_power_bound h⟩

end SpectralCost
