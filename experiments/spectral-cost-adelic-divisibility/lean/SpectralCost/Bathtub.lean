import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
namespace SpectralCost
open MeasureTheory Set Real Filter

variable {β K ε C X : ℝ}

theorem bathtub_pointwise (hb : β < 1) {u τ y : ℝ} (hu : 0 < u) (ht : 0 < τ)
    (hy : 0 ≤ y ∧ y ≤ K) :
    (y - (Ioc 0 τ).indicator (fun _ => K) u) * (u ^ (β-1) - τ ^ (β-1)) ≤ 0 := by
  by_cases h : u ≤ τ
  · rw [indicator_of_mem (show u ∈ Ioc 0 τ from ⟨hu,h⟩)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2)
      (sub_nonneg.mpr (rpow_le_rpow_of_nonpos hu h (by linarith)))
  · rw [indicator_of_notMem (show u ∉ Ioc 0 τ from fun e => h e.2), sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy.1
      (sub_nonpos.mpr (rpow_le_rpow_of_nonpos ht (le_of_not_ge h) (by linarith)))

lemma bounded_integrable {H : ℝ → ℝ} (hm : Measurable H)
    (hH : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ H u ∧ H u ≤ K) :
    IntegrableOn H (Ioc 0 1) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_of_nonneg (hH u hu).1]
  exact (hH u hu).2

theorem bathtub_bound (hb : 0 < β) (hb' : β < 1) (hK : 0 ≤ K) {H : ℝ → ℝ}
    (hm : Measurable H) (hH : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ H u ∧ H u ≤ K)
    (he : ε = ∫ u in Ioc (0 : ℝ) 1, H u) :
    (∫ u in Ioc (0 : ℝ) 1, H u * u ^ (β-1)) ≤ K ^ (1-β) * ε ^ β / β := by
  have hi := bounded_integrable hm hH
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using (hH u hu).1
  have he0 : 0 ≤ ε := he ▸ integral_nonneg_of_ae hn
  have heK : ε ≤ K := by
    rw [he]
    simpa [setIntegral_const, volume_real_Ioc] using
      setIntegral_mono_on hi (integrableOn_const (C := K) measure_Ioc_lt_top.ne)
        measurableSet_Ioc (fun u hu => (hH u hu).2)
  rcases hK.eq_or_lt with hK|hK
  · have ez := le_antisymm (heK.trans hK.ge) he0
    rw [← hK, ez, zero_rpow hb.ne', mul_zero, zero_div]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp (he.symm.trans ez)] with u hu
    simp [show H u = 0 from hu]
  rcases he0.eq_or_lt with he0|he0
  · rw [← he0, zero_rpow hb.ne', mul_zero, zero_div]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp (he.symm.trans he0.symm)] with u hu
    simp [show H u = 0 from hu]
  let τ := ε/K
  have ht : 0 < τ := div_pos he0 hK
  have ht1 : τ ≤ 1 := (div_le_one hK).mpr heK
  let J := (Ioc 0 τ).indicator (fun _ => K)
  let w := fun u : ℝ => u ^ (β-1)
  have hw : IntegrableOn w (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hJ : IntegrableOn J (Ioc 0 1) :=
    (integrableOn_const (C := K) measure_Ioc_lt_top.ne).indicator measurableSet_Ioc
  have hiw : IntegrableOn (fun u => H u * w u) (Ioc 0 1) := by
    apply Integrable.bdd_mul (c := K) hw hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa [norm_of_nonneg (hH u hu).1] using (hH u hu).2
  have hJw : IntegrableOn (fun u => J u * w u) (Ioc 0 1) := by
    apply Integrable.bdd_mul (c := K) hw hJ.aestronglyMeasurable
    filter_upwards with u
    simp only [J, indicator]
    split <;> simp [hK.le, abs_of_pos hK]
  have sub : Ioc 0 τ ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right ht1
  have mass : (∫ u in Ioc (0 : ℝ) 1, J u) = ε := by
    rw [show J = _ from rfl, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr sub,
      setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left ht.le, smul_eq_mul]
    exact div_mul_cancel₀ _ hK.ne'
  have bound := setIntegral_mono_on hiw (hJw.add ((hi.sub hJ).mul_const (w τ)))
    measurableSet_Ioc (fun u hu => by
      change H u * w u ≤ J u * w u + (H u - J u) * w τ
      have hh : (H u - J u) * (w u - w τ) ≤ 0 := bathtub_pointwise hb' hu.1 ht (hH u hu)
      linarith)
  simp only [Pi.add_apply] at bound
  rw [integral_add hJw ((hi.sub hJ).mul_const _), integral_mul_const, integral_sub' hi hJ,
    mass, ← he, sub_self, zero_mul, add_zero] at bound
  refine bound.trans_eq ?_
  simp only [J, ← indicator_mul_left]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr sub, integral_const_mul,
    ← intervalIntegral.integral_of_le ht.le]
  unfold w
  rw [integral_rpow (.inl (by linarith)), sub_add_cancel, zero_rpow hb.ne', sub_zero,
    div_rpow he0.le hK.le, rpow_sub hK, rpow_one]
  ring

theorem weighted_am_gm_cost (hb : 0 < β) (hb' : β < 1) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hx : 0 < X) (_hc : 0 ≤ C) (h : β*C ≤ ε^β * K^(1-β)) :
    C * (β/(1-β))^(1-β) * X^(β-1) ≤ ε + K/X := by
  have hd := sub_pos.mpr hb'
  have hg := geom_mean_le_arith_mean2_weighted hb.le hd.le he
    (show 0 ≤ K * (β/(1-β)) * X⁻¹ by positivity) (by ring)
  rw [mul_rpow (by positivity) (by positivity), mul_rpow hk (by positivity),
    inv_rpow hx.le, ← rpow_neg hx.le, neg_sub] at hg
  apply le_of_mul_le_mul_left _ hb
  calc
    _ = β*C * ((β/(1-β))^(1-β) * X^(β-1)) := by ring
    _ ≤ ε^β * K^(1-β) * ((β/(1-β))^(1-β) * X^(β-1)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      exact show ε^β * K^(1-β) * ((β/(1-β))^(1-β) * X^(β-1)) =
        ε^β * (K^(1-β) * (β/(1-β))^(1-β) * X^(β-1)) by ring
    _ ≤ _ := hg.trans_eq (by field_simp)

theorem half_cost (he : 0 ≤ ε) (hk : 0 ≤ K) (hx : 0 < X) (hc : 0 ≤ C)
    (h : (1/2 : ℝ)*C ≤ ε^(1/2 : ℝ) * K^(1-(1/2 : ℝ))) :
    C^2 / 4 ≤ ε*K ∧ C * X^(-(1/2 : ℝ)) ≤ ε + K/X := by
  have hg := weighted_am_gm_cost (by norm_num) (by norm_num) he hk hx hc h
  norm_num at hg
  constructor
  · rw [show 1-(1/2 : ℝ) = 1/2 by norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow (√ε), sq_sqrt he, sq_sqrt hk] at hh
    linarith
  · exact hg

end SpectralCost
