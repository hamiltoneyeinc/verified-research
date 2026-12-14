import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
namespace SpectralCost
open MeasureTheory Set intervalIntegral

def g (t : ℝ) : ℝ := 2 * max (t - 1) 0 - 3 * max (t - 2) 0 + max (t - 4) 0

theorem g_nonneg (t : ℝ) : 0 ≤ g t := by unfold g; grind
theorem g_le_two (t : ℝ) : g t ≤ 2 := by unfold g; grind
theorem g_eq_zero_of_le_one (t : ℝ) (h : t ≤ 1) : g t = 0 := by unfold g; grind
theorem g_eq_zero_of_ge_four (t : ℝ) (h : 4 ≤ t) : g t = 0 := by unfold g; grind
theorem g_at_two : g 2 = 2 := by norm_num [g]
theorem continuous_g : Continuous g := by unfold g; fun_prop

private theorem pieces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (hz : ∀ t, g t = 0 → F t = 0)
    (hc : ∀ t, 0 < t → ContinuousAt F t) :
    (∫ t in Ioi (0 : ℝ), F t) = (∫ t in (1 : ℝ)..2, F t) + ∫ t in (2 : ℝ)..4, F t := by
  have hi (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact fun t ht => (hc t (ha.trans_le ht.1)).continuousWithinAt
  rw [integral_add_adjacent_intervals (hi 1 2 (by norm_num) (by norm_num))
    (hi 2 4 (by norm_num) (by norm_num)), integral_of_le (by norm_num : (1 : ℝ) ≤ 4)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t ht => lt_trans zero_lt_one ht.1) ?_
  intro t ht
  apply hz
  by_cases h : t ≤ 1
  · exact g_eq_zero_of_le_one t h
  · exact g_eq_zero_of_ge_four t (le_of_not_ge fun h' => ht.2 ⟨lt_of_not_ge h, h'⟩)

private lemma affine_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (A B : ℝ)
    (hg : ∀ t ∈ Icc a b, g t = A * t + B) :
    (∫ t in a..b, g t / t ^ 2) = A * Real.log (b/a) + B * (1/a - 1/b) := by
  have h : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun e => ha.not_ge e.1
  have hi : IntervalIntegrable (fun t : ℝ => 1/t) volume a b :=
    (continuousOn_const.div continuousOn_id (fun _ hx h' => h (h' ▸ hx))).intervalIntegrable
  have hj : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume a b :=
    intervalIntegrable_zpow (.inr h)
  calc
    _ = ∫ t in a..b, A * (1 / t) + B * t ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro t ht
      have ht' := ha.trans_le ht.1
      dsimp
      rw [hg t ht]
      norm_num
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_add (hi.const_mul A) (hj.const_mul B),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab),
        integral_zpow (.inr ⟨by norm_num, h⟩)]
      norm_num
      left; ring

theorem integral_g_div_sq : (∫ t in Ioi (0 : ℝ), g t / t ^ 2) = Real.log 2 := by
  rw [pieces _ (by intro t h; simp [h]) (by
    intro t ht; exact continuous_g.continuousAt.div (by fun_prop) (by positivity)),
    affine_real (by norm_num) (by norm_num) 2 (-2) (by unfold g; simp only [mem_Icc]; intros; grind),
    affine_real (by norm_num) (by norm_num) (-1) 4 (by unfold g; simp only [mem_Icc]; intros; grind)]
  norm_num
  ring

private lemma affine_complex {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (A B : ℝ)
    (hg : ∀ t ∈ Icc a b, g t = A * t + B) (s : ℂ) (hs : s ≠ 0) (hs' : s ≠ 1) :
    (∫ t in a..b, (t : ℂ) ^ (-s - 1) • (g t : ℂ)) =
    A * (((b : ℂ) ^ (1-s) - (a : ℂ) ^ (1-s)) / (1-s)) +
    B * (((b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)) / (-s)) := by
  have h : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun e => ha.not_ge e.1
  have hi (r : ℂ) : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ r) volume a b :=
    intervalIntegrable_cpow (.inr h)
  calc
    _ = ∫ t in a..b, (A : ℂ) * (t : ℂ) ^ (-s) + (B : ℂ) * (t : ℂ) ^ (-s-1) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro t ht
      have ht' := ha.trans_le ht.1
      have he := Complex.cpow_add (-s-1) 1 (Complex.ofReal_ne_zero.mpr ht'.ne')
      rw [sub_add_cancel, Complex.cpow_one] at he
      simp only [smul_eq_mul, hg t ht, Complex.ofReal_add, Complex.ofReal_mul, he]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cpow (.inr ⟨fun e => hs' (neg_injective e), h⟩),
        integral_cpow (.inr ⟨by intro e; apply hs; linear_combination -e, h⟩),
        sub_add_cancel, show -s+1 = 1-s by ring]

theorem mellin_g_neg (s : ℂ) (hs : s ≠ 0) (hs' : s ≠ 1) :
    mellin (fun t => (g t : ℂ)) (-s) =
    ((2 : ℂ) ^ (1 - s) - 1) * ((2 : ℂ) ^ (1 - s) - 2) / (s * (s - 1)) := by
  unfold mellin
  rw [pieces _ (by intro t h; simp [h]) (by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr ht.ne')).smul
      (Complex.continuous_ofReal.comp continuous_g).continuousAt),
    affine_complex (by norm_num) (by norm_num) 2 (-2)
      (by unfold g; simp only [mem_Icc]; intros; grind) s hs hs',
    affine_complex (by norm_num) (by norm_num) (-1) 4
      (by unfold g; simp only [mem_Icc]; intros; grind) s hs hs']
  have h4 (z : ℂ) : (4 : ℂ) ^ z = (2 : ℂ) ^ z * (2 : ℂ) ^ z := by
    simpa using (show (4 : ℂ) = 2*2 by norm_num).symm ▸
      (Complex.mul_cpow_ofReal_nonneg (a := 2) (b := 2) (by norm_num) (by norm_num) z)
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one, Complex.one_cpow]
  rw [h4, h4, sub_eq_add_neg 1 s, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one, ← sub_eq_add_neg]
  have h1 := sub_ne_zero.mpr hs'
  have h2 := sub_ne_zero.mpr hs'.symm
  field_simp
  ring

theorem mellin_g_neg_ne_zero (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin (fun t => (g t : ℂ)) (-s) ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h : ‖(2 : ℂ) ^ (1-s)‖ = (2 : ℝ) ^ (1-s.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1-s)
  have hlo : 1 < ‖(2 : ℂ) ^ (1-s)‖ := by rw [h]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hhi : ‖(2 : ℂ) ^ (1-s)‖ < 2 := by
    rw [h]; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show 1-s.re < 1 by linarith)
  rw [mellin_g_neg s h0 h1]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by intro e; rw [e] at hlo; simp at hlo))
    (sub_ne_zero.mpr (by intro e; rw [e] at hhi; norm_num at hhi))) (mul_ne_zero h0 (sub_ne_zero.mpr h1))

end SpectralCost
