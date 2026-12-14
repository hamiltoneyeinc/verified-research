import SpectralCost.Certificate

noncomputable section
namespace SpectralCost
open MeasureTheory Set

def K_b (b t : ℝ) := g t + b * g (t / 16)
def ρ_b (b : ℝ) : ℂ := (Complex.log b + Complex.I * Real.pi) / Complex.log 16
def planted (b : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, (-b)^j * K_b b (t/16^j)
def remainder (b : ℝ) (n : ℕ) (t : ℝ) := b^n * g (t/16^n)

private lemma log16_ne : Complex.log 16 ≠ 0 := by
  have h := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ) < 16)).ne'
  rw [Complex.ofReal_log (by norm_num)] at h
  norm_num at h
  exact h

theorem planted_zero {b : ℝ} (hb : 0 < b) : 1 + (b : ℂ) * (16 : ℂ)^(-ρ_b b) = 0 := by
  have h := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [Complex.cpow_neg, Complex.cpow_def_of_ne_zero (by norm_num : (16 : ℂ) ≠ 0),
    ρ_b, mul_div_cancel₀ _ log16_ne, Complex.exp_add, Complex.exp_log h, mul_comm Complex.I,
    Complex.exp_pi_mul_I]
  field_simp
  ring

lemma planted_re {b : ℝ} (hb : 0 < b) : (ρ_b b).re = Real.log b / Real.log 16 := by
  have hl := Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 16)
  norm_num only [Complex.ofReal_ofNat] at hl
  rw [ρ_b, ← hl, ← Complex.ofReal_log hb.le]
  rw [Complex.div_ofReal_re]; simp

lemma log_16 : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num

theorem planted_four : (ρ_b 4).re = 1/2 := by
  rw [planted_re (by norm_num), log_16, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  push_cast
  field_simp

theorem planted_eight : (ρ_b 8).re = 3/4 := by
  rw [planted_re (by norm_num), log_16, show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  push_cast
  field_simp

theorem planted_telescope (b : ℝ) (n : ℕ) (hn : Odd n) (t : ℝ) :
    planted b n t = g t + b^n * g (t/16^n) := by
  let f (j : ℕ) := (-b)^j * g (t/16^j)
  have e (j : ℕ) : (-b)^j * K_b b (t/16^j) = -(f (j+1) - f j) := by
    simp only [f, K_b, pow_succ, div_div]
    ring
  simp only [planted, e, Finset.sum_neg_distrib, Finset.sum_range_sub]
  simp [f, hn.neg_pow]

theorem planted_majorizes {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : Odd n) (t : ℝ) :
    g t ≤ planted b n t := by
  rw [planted_telescope b n hn]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (g_nonneg _))

lemma remainder_profile {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Profile (remainder b n) (2*b^n) := by
  refine ⟨by unfold remainder; have := continuous_g; fun_prop, fun t _ => ?_, fun t ht => ?_⟩
  · exact ⟨mul_nonneg (by positivity) (g_nonneg _), by
      rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (g_le_two _) (by positivity)⟩
  · rw [remainder, g_eq_zero_of_le_one _ ((div_le_one (by positivity)).mpr
      (ht.2.le.trans (one_le_pow₀ (by norm_num)))), mul_zero]

theorem planted_height {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IsGreatest (remainder b n '' Ioi 0) (2*b^n) := by
  refine ⟨⟨2*16^n, show (0:ℝ) < 2*16^n by positivity, ?_⟩, ?_⟩
  · rw [remainder, mul_div_cancel_right₀ _ (by positivity), g_at_two, mul_comm]
  · rintro _ ⟨t,ht,rfl⟩; exact ((remainder_profile hb n).bounds _ ht).2

lemma transform_scale (F : ℝ → ℝ) (s : ℂ) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    transform (fun t => b * F (t/a)) s = (b : ℂ) * (a : ℂ)^(-s) * transform F s := by
  have he := mellin_comp_mul_left (fun t => (F t : ℂ)) (-s) (inv_pos.mpr ha)
  rw [neg_neg, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg, smul_eq_mul] at he
  rw [transform, mul_assoc, transform, ← he]
  simp only [Complex.ofReal_mul, div_eq_inv_mul]
  exact mellin_const_smul _ _ (b : ℂ)

theorem planted_excess (b : ℝ) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), (b^n * g (t/16^n)) / t^2) = (b/16)^n * Real.log 2 := by
  apply Complex.ofReal_injective
  change (loss (fun t => b^n * g (t/16^n)) : ℂ) = _
  rw [← Profile.at_one, transform_scale _ _ _ (by positivity), Profile.at_one,
    show loss g = Real.log 2 from integral_g_div_sq, Complex.cpow_neg, Complex.cpow_one, div_pow]
  push_cast
  ring

theorem generator_transform {b : ℝ} (hb : 0 < b) (s : ℂ) (hs : 0 < s.re) :
    transform (K_b b) s = (1 + (b : ℂ) * (16 : ℂ)^(-s)) * transform g s := by
  have h : Profile (fun t => b * g (t/16)) (2*b) := by
    have p := remainder_profile hb 1
    unfold remainder at p
    simpa using p
  have h' : transform (K_b b) s = transform g s + transform (fun t => b*g (t/16)) s := by
    simp only [transform, mellin, K_b, Complex.ofReal_add, smul_add]
    exact integral_add (g_profile.regular hs).1 (h.regular hs).1
  rw [h', transform_scale _ _ _ (by norm_num)]
  push_cast
  ring

theorem generator_zero {b : ℝ} (hb : 0 < b) (hs : 0 < (ρ_b b).re) :
    transform (K_b b) (ρ_b b) = 0 := by
  rw [generator_transform hb _ hs, planted_zero hb, zero_mul]

theorem planted_spectral {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : Odd n)
    (h : 0 < (ρ_b b).re) (h' : (ρ_b b).re < 1) :
    (ρ_b b).re * ‖transform g (ρ_b b)‖ ≤
      ((b/16)^n * Real.log 2) ^ (ρ_b b).re * (2*b^n)^(1-(ρ_b b).re) := by
  have e : (16:ℂ)^(-ρ_b b) = -(b : ℂ)⁻¹ := by
    have := planted_zero hb
    have hz := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
    linear_combination this
  have hp : ((16:ℂ)^n)^(-ρ_b b) = ((16:ℂ)^(-ρ_b b))^n := by
    have he := Complex.cpow_mul_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 16) n (-ρ_b b)
    rw [Real.rpow_natCast] at he
    push_cast at he
    rw [← he, Complex.cpow_nat_mul]
  have hm : transform (remainder b n) (ρ_b b) = -transform g (ρ_b b) := by
    unfold remainder
    rw [transform_scale _ _ _ (by positivity)]
    push_cast
    rw [hp, e, hn.neg_pow, inv_pow]
    have hz := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
  have q := (remainder_profile hb n).spectral h h'
  rw [hm, norm_neg, show loss (remainder b n) = _ from planted_excess b n] at q
  exact q

def plantedConstant (b : ℝ) :=
  ‖transform g (ρ_b b)‖ * ((ρ_b b).re / (1-(ρ_b b).re))^(1-(ρ_b b).re)

theorem planted_lower {b : ℝ} (hb : 0 < b) (h : 0 < (ρ_b b).re) (h' : (ρ_b b).re < 1)
    {n : ℕ} (hn : Odd n) {X : ℝ} (hx : 0 < X) :
    0 < plantedConstant b ∧ plantedConstant b * X^((ρ_b b).re-1) ≤
      (b/16)^n * Real.log 2 + 2*b^n/X := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨mul_pos (norm_pos_iff.mpr (mellin_g_neg_ne_zero _ h h'))
    (Real.rpow_pos_of_pos (div_pos h (sub_pos.mpr h')) _),
    weighted_am_gm_cost h h' (by positivity) (by positivity) hx (norm_nonneg _)
      (planted_spectral hb hn h h')⟩

theorem planted_matching {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (b/16)^n * Real.log 2 + 2*b^n/16^n =
      (Real.log 2 + 2) * ((16:ℝ)^n)^((ρ_b b).re-1) := by
  have he : (16:ℝ)^((ρ_b b).re) = b := by
    rw [planted_re hb, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _
      (Real.log_pos (by norm_num : (1:ℝ) < 16)).ne', Real.exp_log hb]
  rw [Real.rpow_sub_one (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num), he, div_pow]
  ring

theorem planted_exponents : (ρ_b 4).re - 1 = -(1/2 : ℝ) ∧ (ρ_b 8).re - 1 = -(1/4 : ℝ) := by
  rw [planted_four, planted_eight]; norm_num


/-- Any finite signed combination of dilates, with all dilation factors at least one. -/
def generated (b : ℝ) (m : ℕ) (a c : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range m, c j * K_b b (t/a j)

lemma generator_profile {b : ℝ} (hb : 0 < b) : Profile (K_b b) (2+2*b) := by
  refine ⟨by unfold K_b; have := continuous_g; fun_prop, fun t _ => ?_, fun t ht => ?_⟩
  · exact ⟨add_nonneg (g_nonneg _) (mul_nonneg hb.le (g_nonneg _)),
      add_le_add (g_le_two _) (by rw [mul_comm 2 b]; exact mul_le_mul_of_nonneg_left (g_le_two _) hb.le)⟩
  · simp [K_b, g_eq_zero_of_le_one _ ht.2.le,
      g_eq_zero_of_le_one _ (show t / 16 ≤ 1 by linarith [ht.2])]

lemma generated_zero {b : ℝ} (hb : 0 < b) (hs : 0 < (ρ_b b).re) {m : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i < m, 1 ≤ a i) (c : ℕ → ℝ) : transform (generated b m a c) (ρ_b b) = 0 := by
  let s := ρ_b b
  have hc := ((generator_profile hb).regular hs).1
  have hi (j : ℕ) (hj : j ∈ Finset.range m) :
      MellinConvergent (fun t => (↑(c j * K_b b (t/a j)) : ℂ)) (-s) := by
    have e := (MellinConvergent.comp_mul_left (inv_pos.mpr
      (zero_lt_one.trans_le (ha j (Finset.mem_range.mp hj))))).mpr hc
    simp only [Complex.ofReal_mul, div_eq_inv_mul]
    exact e.const_smul (c j : ℂ)
  simp only [transform, mellin, generated, Complex.ofReal_sum, Finset.smul_sum]
  rw [integral_finsetSum (f := fun j (t:ℝ) => (t:ℂ)^(-s-1) •
    (↑(c j*K_b b (t/a j)):ℂ)) _ hi]
  refine Finset.sum_eq_zero fun j hj => ?_
  change transform (fun t => c j*K_b b (t/a j)) s = 0
  rw [transform_scale _ _ _ (zero_lt_one.trans_le (ha j (Finset.mem_range.mp hj))),
    generator_zero hb hs, mul_zero]

theorem planted_finite_lower {b : ℝ} (hb : 0 < b) (h : 0 < (ρ_b b).re) (h' : (ρ_b b).re < 1)
    {m : ℕ} {a c : ℕ → ℝ} (ha : ∀ i < m, 1 ≤ a i) {K : ℝ}
    (hf : ∀ t : ℝ, 0 < t → g t ≤ generated b m a c t ∧ generated b m a c t ≤ g t + K)
    {X : ℝ} (hx : 0 < X) :
    plantedConstant b * X^((ρ_b b).re-1) ≤ loss (fun t => generated b m a c t - g t) + K/X := by
  let F := generated b m a c
  have hm : Measurable F := by
    unfold F generated
    refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
    exact (generator_profile hb).meas.comp (measurable_id.div_const _)
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : F t = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have he := ha i (Finset.mem_range.mp hi)
    have hp := zero_lt_one.trans_le he
    rw [(generator_profile hb).gap _ ⟨div_pos ht.1 hp, (div_lt_one hp).mpr (ht.2.trans_le he)⟩,
      mul_zero]
  have pf : Profile F (2+K) :=
    ⟨hm, fun t ht => ⟨(g_nonneg _).trans (hf t ht).1,
      (hf t ht).2.trans (add_le_add (g_le_two _) le_rfl)⟩, hz⟩
  have ph : Profile (fun t => F t - g t) K := by
    refine ⟨hm.sub continuous_g.measurable, fun t ht => ⟨sub_nonneg.mpr (hf t ht).1,
      sub_le_iff_le_add'.mpr (hf t ht).2⟩, ?_⟩
    intro t ht; rw [hz t ht, g_profile.gap t ht, sub_zero]
  have hs := ph.spectral h h'
  rw [transform_sub pf g_profile h, show transform F (ρ_b b) = 0 from generated_zero hb h ha c,
    zero_sub, norm_neg] at hs
  exact weighted_am_gm_cost h h' ph.loss_bounds.1 ph.nonneg hx (norm_nonneg _) hs

/-- Attainable costs of finite majorants for the compact generator. -/
def generatorCost (b X : ℝ) : Set ℝ :=
  {z | ∃ (m : ℕ) (a c : ℕ → ℝ) (K : ℝ), (∀ i < m, 1 ≤ a i) ∧
    (∀ t : ℝ, 0 < t → g t ≤ generated b m a c t ∧ generated b m a c t ≤ g t + K) ∧
    z = loss (fun t => generated b m a c t - g t) + K/X}

theorem planted_uniform_upper {b : ℝ} (hb : 0 < b) (h : 0 < (ρ_b b).re)
    {X : ℝ} (hx : 16 ≤ X) :
    ∃ z ∈ generatorCost b X, z ≤ 256*(Real.log 2+2)*X^((ρ_b b).re-1) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by linarith : 1 ≤ X/16)
    (by norm_num : (1:ℝ) < 16^2)
  let n := 2*k+1
  have hn : Odd n := ⟨k,rfl⟩
  let Y := (16:ℝ)^n
  have hy : 0 < Y := by unfold Y; positivity
  have h1 : Y ≤ X := by
    unfold Y n; rw [pow_succ, pow_mul]; exact (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mp hk
  have h2 : X ≤ 256*Y := by
    unfold Y n; rw [pow_succ, pow_mul]
    rw [pow_succ] at hk'
    exact ((div_lt_iff₀ (by norm_num : (0:ℝ) < 16)).mp hk').le.trans_eq (by ring)
  refine ⟨(b/16)^n * Real.log 2 + 2*b^n/X, ?_, ?_⟩
  · refine ⟨n, fun i => 16^i, fun i => (-b)^i, 2*b^n, fun i _ => one_le_pow₀ (by norm_num), ?_, ?_⟩
    · intro t ht
      change g t ≤ planted b n t ∧ planted b n t ≤ _
      refine ⟨planted_majorizes hb hn _, ?_⟩
      rw [planted_telescope b n hn]
      exact add_le_add le_rfl ((remainder_profile hb n).bounds t ht).2
    · have he : (fun t => generated b n (fun i => 16^i) (fun i => (-b)^i) t - g t) =
          remainder b n := by
        funext t
        change planted b n t - g t = _
        rw [planted_telescope b n hn, add_sub_cancel_left]; rfl
      rw [he, show loss (remainder b n) = _ from planted_excess b n]
  · have hx0 : 0 < X := hy.trans_le h1
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    calc
      _ ≤ (b/16)^n * Real.log 2 + 2*b^n/Y :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hy h1)
      _ = (Real.log 2 + 2) * Y^((ρ_b b).re-1) := planted_matching hb n
      _ ≤ _ := by
        rw [Real.rpow_sub_one hy.ne', Real.rpow_sub_one hx0.ne', mul_comm 256,
          mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← mul_div_assoc, div_le_div_iff₀ hy hx0]
        exact (mul_le_mul (Real.rpow_le_rpow hy.le h1 h.le) h2 hx0.le (by positivity)).trans_eq (by ring)

theorem planted_two_sided {b : ℝ} (hb : 0 < b) (h : 0 < (ρ_b b).re) (h' : (ρ_b b).re < 1)
    {X : ℝ} (hx : 16 ≤ X) :
    0 < plantedConstant b ∧
      plantedConstant b * X^((ρ_b b).re-1) ≤ sInf (generatorCost b X) ∧
      sInf (generatorCost b X) ≤ 256*(Real.log 2+2)*X^((ρ_b b).re-1) := by
  obtain ⟨z,hz,hu⟩ := planted_uniform_upper hb h hx
  have hl : plantedConstant b * X^((ρ_b b).re-1) ∈ lowerBounds (generatorCost b X) := by
    rintro _ ⟨m,a,c,K,ha,hf,rfl⟩
    exact planted_finite_lower hb h h' ha hf (by linarith)
  exact ⟨mul_pos (norm_pos_iff.mpr (mellin_g_neg_ne_zero _ h h'))
    (Real.rpow_pos_of_pos (div_pos h (sub_pos.mpr h')) _),
    le_csInf ⟨z,hz⟩ hl, (csInf_le ⟨_,hl⟩ hz).trans hu⟩

end SpectralCost
