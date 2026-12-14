import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.RemovableSingularity
import SpectralCost.Spline
import SpectralCost.Bathtub
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
namespace SpectralCost
open MeasureTheory Set Filter Topology

structure Floors where
  ι : Type
  [finite : Fintype ι]
  a : ι → ℚ
  c : ι → ℚ
  pos : ∀ i, 0 < a i
  small : ∀ i, a i ≤ 1

attribute [instance] Floors.finite

namespace Floors
variable (d : Floors)

def f (t : ℝ) : ℝ := ∑ i, (d.c i : ℝ) * ⌊(d.a i : ℝ) * t⌋
def h (t : ℝ) : ℝ := d.f t - g t
def B : ℝ := ∑ i, |(d.c i : ℝ)|
def K : ℝ := -∑ i, (d.c i : ℝ)
def eps : ℝ := ∫ t in Ioi (0 : ℝ), d.h t / t^2
def Balanced : Prop := ∑ i, (d.c i : ℝ) * (d.a i : ℝ) = 0
def Clears (L : ℝ) : Prop := ∀ i, ∃ z : ℤ, (d.a i : ℝ) * L = z

lemma apos (i : d.ι) : 0 < (d.a i : ℝ) := by exact_mod_cast d.pos i
lemma ale (i : d.ι) : (d.a i : ℝ) ≤ 1 := by exact_mod_cast d.small i
lemma scale (i : d.ι) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (d.a i : ℝ) * t ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos (d.apos i) ht.1, (mul_le_of_le_one_left ht.1.le (d.ale i)).trans_lt ht.2⟩

theorem f_c_eq_zero_on_Ioo_0_1 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : d.f t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [Int.floor_eq_zero_iff.mpr ⟨(d.scale i t ht).1.le, (d.scale i t ht).2⟩]
  simp

theorem f_c_eq_neg_sum_fract (hb : d.Balanced) (t : ℝ) :
    d.f t = -∑ i, (d.c i : ℝ) * Int.fract ((d.a i : ℝ) * t) := by
  simp only [Int.fract, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_mul, show ∑ i, (d.c i : ℝ) * (d.a i : ℝ) = 0 from hb, zero_mul,
    zero_sub, neg_neg, f]

def period : ℕ := 5 * ∏ i, (d.a i).den

lemma period_ge : 5 ≤ d.period :=
  Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => (d.a i).den_pos)

lemma clears_period : d.Clears d.period := by
  intro i
  obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem (fun j => (d.a j).den) (Finset.mem_univ i)
  refine ⟨(d.a i).num * (5 * n), ?_⟩
  have hd : (0 : ℝ) < (d.a i).den := by exact_mod_cast (d.a i).den_pos
  unfold period
  rw [hn, Rat.cast_def]
  push_cast
  field_simp

lemma periodic_of_clears (hb : d.Balanced) {L : ℝ} (hl : d.Clears L) :
    Function.Periodic d.f L := by
  intro t
  rw [d.f_c_eq_neg_sum_fract hb, d.f_c_eq_neg_sum_fract hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z,hz⟩ := hl i
  rw [mul_add, hz, Int.fract_add_intCast]

theorem f_c_periodic (hb : d.Balanced) : Function.Periodic d.f (d.period : ℝ) :=
  d.periodic_of_clears hb d.clears_period

theorem f_c_symmetry (hb : d.Balanced) {L : ℝ} (hl : d.Clears L) (t : ℝ)
    (ht : ∀ i, ¬ ∃ z : ℤ, (d.a i : ℝ) * t = z) : d.f t + d.f (L-t) = d.K := by
  rw [d.f_c_eq_neg_sum_fract hb, d.f_c_eq_neg_sum_fract hb, ← neg_add,
    ← Finset.sum_add_distrib, K]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z,hz⟩ := hl i
  have hne : Int.fract ((d.a i : ℝ) * t) ≠ 0 :=
    fun e => ht i ⟨_, (Int.fract_eq_zero_iff.mp e).choose_spec.symm⟩
  rw [mul_sub, hz, sub_eq_neg_add, Int.fract_add_intCast, Int.fract_neg hne]
  ring

theorem f_c_attains (hb : d.Balanced) {L : ℝ} (hl : d.Clears L)
    (t : ℝ) (ht : t ∈ Ioo (L-1) L) : d.f t = d.K := by
  have hu : L-t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have he := d.f_c_symmetry hb hl (L-t) (by
    intro i
    rintro ⟨z,hz⟩
    have hh := d.scale i _ hu
    rw [hz] at hh
    have hz0 : 0 < z := by exact_mod_cast hh.1
    have hz1 : z < 1 := by exact_mod_cast hh.2
    omega)
  rwa [d.f_c_eq_zero_on_Ioo_0_1 _ hu, zero_add, sub_sub_cancel] at he

theorem periodicity_reduction (hb : d.Balanced) {L : ℝ} (hl : d.Clears L)
    (hL : 4 ≤ L) (hm : ∀ t ∈ Ioo 0 L, g t ≤ d.f t) (t : ℝ) (ht : 0 < t) :
    g t ≤ d.f t := by
  by_cases h : t < L
  · exact hm t ⟨ht,h⟩
  rw [g_eq_zero_of_ge_four _ (hL.trans (le_of_not_gt h)),
    ← (d.periodic_of_clears hb hl).sub_zsmul_eq ⌊t/L⌋, zsmul_eq_mul]
  have h0 : 0 < L := by linarith
  have hu : 0 ≤ t - ⌊t/L⌋ * L := sub_nonneg.mpr ((le_div_iff₀ h0).mp (Int.floor_le _))
  rcases hu.eq_or_lt with he|he
  · rw [← he]; simp [f]
  · exact (g_nonneg _).trans (hm _ ⟨he, by linarith [(div_lt_iff₀ h0).mp (Int.lt_floor_add_one (t/L))]⟩)

theorem K_le_B : d.K ≤ d.B := by
  rw [K, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun _ _ => neg_le_abs _

lemma measurable_f : Measurable d.f := by
  unfold f
  refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
  exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_const.mul measurable_id).floor
lemma measurable_h : Measurable d.h := d.measurable_f.sub continuous_g.measurable

end Floors

structure Cert extends Floors where
  balanced : toFloors.Balanced
  majorizes : ∀ t : ℝ, 0 < t → g t ≤ toFloors.f t

namespace Cert
variable (d : Cert)

lemma f_nonneg (t : ℝ) : 0 ≤ d.f t := by
  have hp : (0 : ℝ) < d.period := by exact_mod_cast (show 0 < d.period by have := d.period_ge; omega)
  obtain ⟨n,hn⟩ := exists_nat_gt (-t / (d.period : ℝ))
  rw [← (d.f_c_periodic d.balanced).nsmul n t, nsmul_eq_mul]
  exact (g_nonneg _).trans (d.majorizes _ (by linarith [(div_lt_iff₀ hp).mp hn]))

theorem f_le_K (t : ℝ) : d.f t ≤ d.K := by
  have ev : ∀ᶠ u in 𝓝[>] t, ∀ i, (d.a i : ℝ) * u < ⌊(d.a i : ℝ) * t⌋ + 1 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      (Iio_mem_nhds (Int.lt_floor_add_one _)))
  obtain ⟨u,hu,hu'⟩ := (ev.and self_mem_nhdsWithin).exists
  have hs (i : d.ι) : (⌊(d.a i : ℝ) * t⌋ : ℝ) < d.a i * u :=
    (Int.floor_le _).trans_lt (mul_lt_mul_of_pos_left hu' (d.apos i))
  have he (i : d.ι) : ⌊(d.a i : ℝ) * u⌋ = ⌊(d.a i : ℝ) * t⌋ :=
    Int.floor_eq_iff.mpr ⟨(hs i).le, hu i⟩
  have hx := d.f_c_symmetry d.balanced d.clears_period u (by
    intro i
    rintro ⟨z,hz⟩
    have h := hs i
    rw [← he i, hz, Int.floor_intCast] at h
    exact lt_irrefl _ h)
  have heq : d.f u = d.f t := by simp only [Floors.f, he]
  rw [← hx, heq]
  exact le_add_of_nonneg_right (d.f_nonneg _)

lemma K_nonneg : 0 ≤ d.K := (d.f_nonneg 0).trans (d.f_le_K 0)

theorem h_bounds (t : ℝ) (ht : 0 < t) : 0 ≤ d.h t ∧ d.h t ≤ d.K :=
  ⟨sub_nonneg.mpr (d.majorizes t ht), (sub_le_self _ (g_nonneg t)).trans (d.f_le_K _)⟩

lemma h_zero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : d.h t = 0 := by
  rw [Floors.h, d.f_c_eq_zero_on_Ioo_0_1 _ ht, g_eq_zero_of_le_one _ ht.2.le, sub_zero]

theorem h_c_attains {L : ℝ} (hl : d.Clears L) (hL : 5 ≤ L)
    (t : ℝ) (ht : t ∈ Ioo (L-1) L) : d.h t = d.K := by
  rw [Floors.h, d.f_c_attains d.balanced hl _ ht, g_eq_zero_of_ge_four _ (by linarith [ht.1]), sub_zero]

theorem exact_height : IsGreatest (d.h '' Ioi 0) d.K ∧ IsGreatest (d.f '' Ioi 0) d.K := by
  have hl : (5:ℝ) ≤ d.period := by exact_mod_cast d.period_ge
  have ht : (d.period:ℝ)-1/2 ∈ Ioo ((d.period:ℝ)-1) d.period := ⟨by linarith, by linarith⟩
  have hp : (d.period:ℝ)-1/2 ∈ Ioi 0 := by rw [mem_Ioi]; linarith
  refine ⟨⟨⟨_, hp, d.h_c_attains d.clears_period hl _ ht⟩, ?_⟩,
    ⟨⟨_, hp, d.f_c_attains d.balanced d.clears_period _ ht⟩, ?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩; exact (d.h_bounds t ht).2
  · rintro _ ⟨t,_,rfl⟩; exact d.f_le_K t

theorem intrinsic_height :
    essSup (fun t => |d.h t|) (volume.restrict (Ioi 0)) = d.K ∧
    essSup (fun t => |d.f t|) (volume.restrict (Ioi 0)) = d.K := by
  have hl : (5:ℝ) ≤ d.period := by exact_mod_cast d.period_ge
  let S := Ioo ((d.period:ℝ)-1) d.period
  let μ := volume.restrict (Ioi (0:ℝ))
  have hs : μ S ≠ 0 := by
    have e : S ⊆ Ioi 0 := fun t ht => by rw [mem_Ioi]; linarith [ht.1]
    unfold μ S
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr e, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have : NeBot (ae μ) := by
    have : NeZero μ := ⟨fun h => hs (by rw [h]; simp)⟩
    infer_instance
  have aux (F : ℝ → ℝ) (hu : ∀ t, 0 < t → 0 ≤ F t ∧ F t ≤ d.K)
      (he : ∀ t ∈ S, F t = d.K) : essSup (fun t => |F t|) μ = d.K := by
    have h : (fun t => |F t|) ≤ᵐ[μ] fun _ => d.K := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [abs_of_nonneg (hu t ht).1] using (hu t ht).2
    refine le_antisymm (essSup_le_of_ae_le _ h (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun t => abs_nonneg (F t)))) ?_
    have h' := ae_le_essSup (f := fun t => |F t|) (μ := μ) ⟨d.K,h⟩
    by_contra! hlt
    refine hs (measure_mono_null ?_ (ae_iff.mp h'))
    intro t ht
    simpa [he t ht, abs_of_nonneg d.K_nonneg] using hlt
  exact ⟨aux d.h d.h_bounds (d.h_c_attains d.clears_period hl),
    aux d.f (fun t _ => ⟨d.f_nonneg t, d.f_le_K t⟩) (d.f_c_attains d.balanced d.clears_period)⟩

end Cert

/-- Bounded, nonnegative functions with a gap at the origin. -/
structure Profile (F : ℝ → ℝ) (K : ℝ) : Prop where
  meas : Measurable F
  bounds : ∀ t, 0 < t → 0 ≤ F t ∧ F t ≤ K
  gap : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 0

def transform (F : ℝ → ℝ) (s : ℂ) := mellin (fun t => (F t : ℂ)) (-s)
def loss (F : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), F t / t^2

namespace Profile
open Asymptotics
variable {F : ℝ → ℝ} {K : ℝ} (p : Profile F K)
include p

lemma nonneg : 0 ≤ K := (p.bounds 1 zero_lt_one).1.trans (p.bounds 1 zero_lt_one).2

omit p in
lemma regular_abs (hm : Measurable F) (bound : ∀ t, 0 < t → |F t| ≤ K)
    (gap : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 0) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => (F t : ℂ)) (-s) ∧ DifferentiableAt ℂ (transform F) s := by
  let f := fun t => (F t : ℂ)
  have hc : LocallyIntegrableOn f (Ioi 0) := by
    intro x hx
    refine ⟨Ioc 0 (x+1), mem_nhdsWithin_of_mem_nhds
      (Ioc_mem_nhds hx (by linarith)), ?_⟩
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [f, Complex.norm_real] using bound t ht.1
  have ht : f =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨K, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t h
    simpa [f, Complex.norm_real] using bound t h
  have hb : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t h h'
    simp [f, gap t ⟨h,h'⟩]
  have h1 : (-s).re < 0 := by simp [hs]
  have h2 : -s.re-1 < (-s).re := by simp
  exact ⟨mellinConvergent_of_isBigO_rpow hc ht h1 hb h2,
    (mellin_differentiableAt_of_isBigO_rpow hc ht h1 hb h2).comp s differentiableAt_id.neg⟩

lemma regular {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => (F t : ℂ)) (-s) ∧ DifferentiableAt ℂ (transform F) s :=
  regular_abs p.meas (fun t ht => by rw [abs_of_nonneg (p.bounds t ht).1]; exact (p.bounds t ht).2)
    p.gap hs

lemma invert (s : ℂ) : transform F s =
    ∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (s-1) * (F u⁻¹ : ℂ) := by
  rw [transform, ← mellin_comp_inv, mellin]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ ht => ht.1) ?_
  intro u hu
  have h : 1 < u := lt_of_not_ge fun e => hu.2 ⟨hu.1,e⟩
  simp [p.gap _ ⟨inv_pos.mpr hu.1, inv_lt_one_of_one_lt₀ h⟩]

omit p in
lemma at_one (A : ℝ → ℝ) : transform A 1 = (loss A : ℂ) := by
  rw [transform, mellin, loss, ← integral_complex_ofReal]
  simp only [show (-1:ℂ)-1 = -2 by norm_num, Complex.cpow_neg, Complex.cpow_two,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, mul_comm]

lemma mass : loss F = ∫ u in Ioc (0 : ℝ) 1, F u⁻¹ := by
  apply Complex.ofReal_injective
  rw [← at_one, p.invert]
  simp [integral_complex_ofReal]

lemma inv_bounds (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : 0 ≤ F u⁻¹ ∧ F u⁻¹ ≤ K :=
  p.bounds _ (inv_pos.mpr hu.1)

theorem loss_bounds : 0 ≤ loss F ∧ loss F ≤ K := by
  rw [p.mass]
  have hi := bounded_integrable (p.meas.comp measurable_inv) p.inv_bounds
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun u hu => (p.inv_bounds u hu).1), ?_⟩
  simpa [setIntegral_const, Real.volume_real_Ioc, Function.comp_def] using
    setIntegral_mono_on hi (integrableOn_const (C := K) measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun u hu => (p.inv_bounds u hu).2)

theorem spectral {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    s.re * ‖transform F s‖ ≤ loss F ^ s.re * K ^ (1-s.re) := by
  have h := bathtub_bound hs hs' p.nonneg (p.meas.comp measurable_inv) p.inv_bounds p.mass
  rw [mul_comm, ← le_div_iff₀ hs, mul_comm (loss F ^ s.re), p.invert]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) h)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp [Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    abs_of_nonneg (p.inv_bounds t ht).1, mul_comm]

end Profile

theorem g_profile : Profile g 2 :=
  ⟨continuous_g.measurable, fun t _ => ⟨g_nonneg t,g_le_two t⟩,
    fun _ ht => g_eq_zero_of_le_one _ ht.2.le⟩

theorem transform_sub {F G : ℝ → ℝ} {A B : ℝ} (p : Profile F A) (q : Profile G B)
    {s : ℂ} (hs : 0 < s.re) :
    transform (fun t => F t - G t) s = transform F s - transform G s := by
  simp only [transform, mellin, Complex.ofReal_sub, smul_sub]
  exact integral_sub (p.regular hs).1 (q.regular hs).1

lemma Cert.f_profile (d : Cert) : Profile d.f d.K :=
  ⟨d.measurable_f, fun t _ => ⟨d.f_nonneg t, d.f_le_K t⟩, d.f_c_eq_zero_on_Ioo_0_1⟩
lemma Cert.h_profile (d : Cert) : Profile d.h d.K :=
  ⟨d.measurable_h, d.h_bounds, d.h_zero⟩
theorem Cert.eps_bounds (d : Cert) : 0 ≤ d.eps ∧ d.eps ≤ d.K := d.h_profile.loss_bounds


private lemma floor_conv {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun t => (⌊t⌋ : ℂ)) (-s) := by
  have hb : IntegrableOn ((Ici 1).indicator (fun t : ℝ => t ^ (-s.re))) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ici, inter_eq_left.mpr
      (show Ici (1 : ℝ) ⊆ Ioi 0 from fun _ ht => (zero_lt_one : (0 : ℝ) < 1).trans_le ht),
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine Integrable.mono' hb ?_ ?_
  · exact ((Complex.measurable_ofReal.pow_const _).mul
      ((measurable_of_countable (Int.cast : ℤ → ℂ)).comp Int.measurable_floor)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  by_cases h : 1 ≤ t
  · rw [indicator_of_mem (show t ∈ Ici 1 from h), smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.neg_re, Complex.one_re, Real.rpow_sub_one ht.ne',
      ← Int.natCast_floor_eq_floor ht.le, Int.cast_natCast, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le ht.le) (by positivity)).trans_eq
      (div_mul_cancel₀ _ ht.ne')
  · simp [indicator_of_notMem (show t ∉ Ici 1 from h),
      Int.floor_eq_zero_iff.mpr ⟨ht.le, lt_of_not_ge h⟩]

private lemma mellin_floor {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => (⌊t⌋ : ℂ)) (-s) = riemannZeta s / s := by
  let r := -s-1
  let A (n : ℕ) := Ici ((n : ℝ)+1)
  let F (n : ℕ) := (A n).indicator (fun t : ℝ => (t : ℂ) ^ r)
  have hr : r.re < -1 := by simp [r]; linarith
  have ha (n : ℕ) : A n ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by positivity : 0 < (n : ℝ)+1) h
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    rw [show F n = _ from rfl, integrableOn_indicator_iff measurableSet_Ici,
      inter_eq_left.mpr (ha n), integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_cpow_of_lt hr (by positivity)
  have hv (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F n t‖) = (1 / ((n:ℝ)+1)^s.re) / s.re := by
    simp only [F, norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (ha n), integral_Ici_eq_integral_Ioi]
    have hn : (0 : ℝ) < n+1 := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => t ^ r.re)
      (fun t h => Complex.norm_cpow_eq_rpow_re_of_pos (hn.trans h) _),
      integral_Ioi_rpow_of_lt hr hn, show r.re+1 = -s.re by simp [r],
      Real.rpow_neg hn.le]
    ring
  have hsum : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hv]
    simpa using ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)).div_const s.re
  have he (n : ℕ) : (∫ t in Ioi (0 : ℝ), F n t) = 1 / ((n:ℂ)+1)^s / s := by
    unfold F
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (ha n),
      integral_Ici_eq_integral_Ioi, integral_Ioi_cpow_of_lt hr (by positivity),
      show r+1 = -s by simp [r], Complex.cpow_neg]
    push_cast
    ring
  rw [mellin, zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_div_const]
  simp_rw [← he]
  rw [integral_tsum_of_summable_integral_norm hi hsum]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h : 0 ≤ t := le_of_lt ht
  have hmem (n : ℕ) : t ∈ A n ↔ n ∈ Finset.range ⌊t⌋₊ := by
    rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff h, Nat.cast_succ]; rfl
  rw [tsum_eq_sum (s := Finset.range ⌊t⌋₊) (fun n hn => indicator_of_notMem (mt (hmem n).mp hn) _),
    Finset.sum_congr rfl (g := fun _ => (t : ℂ)^r)
      (fun n hn => indicator_of_mem ((hmem n).mpr hn) _), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Int.natCast_floor_eq_floor h, Int.cast_natCast,
    smul_eq_mul, mul_comm]

namespace Floors
variable (d : Floors)

def poly (s : ℂ) := ∑ i, (d.c i : ℂ) * (d.a i : ℂ) ^ s
def entropy := ∑ i, (d.c i : ℝ) * (d.a i : ℝ) * Real.log (d.a i)

lemma dirichlet {s : ℂ} (hs : 1 < s.re) : transform d.f s = riemannZeta s / s * d.poly s := by
  have hi (i : d.ι) := (MellinConvergent.comp_mul_left (a := (d.a i : ℝ))
    (d.apos i)).mpr (floor_conv hs)
  simp only [transform, mellin, f, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast,
    Complex.ofReal_intCast, smul_eq_mul, Finset.mul_sum, mul_left_comm ((_:ℂ)^(-s-1)) (Rat.cast _)]
  rw [integral_finsetSum (f := fun i (t : ℝ) => (d.c i : ℂ) * ((t : ℂ)^(-s-1) *
    (⌊(d.a i : ℝ)*t⌋ : ℂ))) _ (fun i _ => Integrable.const_mul (hi i) _)]
  unfold poly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  have e := mellin_comp_mul_left (fun t => (⌊t⌋ : ℂ)) (-s) (d.apos i)
  rw [mellin_floor hs, neg_neg, Complex.ofReal_ratCast, smul_eq_mul] at e
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ)^(-s-1) * (⌊(d.a i : ℝ)*t⌋ : ℂ)) = _ from e]
  ring

lemma poly_deriv (s : ℂ) : HasDerivAt d.poly
    (∑ i, (d.c i : ℂ) * ((d.a i : ℂ)^s * Complex.log (d.a i))) s := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h : (d.a i : ℂ) ≠ 0 := by exact_mod_cast (d.pos i).ne'
  simpa using ((hasDerivAt_id' s).const_cpow (.inl h)).const_mul (d.c i : ℂ)

lemma poly_limit (hb : d.Balanced) :
    Tendsto (fun s => riemannZeta s * d.poly s) (𝓝[≠] 1) (𝓝 (d.entropy : ℂ)) := by
  have he : d.poly 1 = 0 := by
    simpa [poly, Balanced] using congrArg Complex.ofReal (show ∑ i, (d.c i : ℝ) * (d.a i : ℝ) = 0 from hb)
  have hd : HasDerivAt d.poly (d.entropy : ℂ) 1 := by
    convert d.poly_deriv 1 using 1
    simp only [entropy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.cpow_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_log (d.apos i).le, Complex.ofReal_ratCast, Complex.ofReal_ratCast, mul_assoc]
  have h := riemannZeta_residue_one.mul hd.tendsto_slope
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs
  rw [slope_def_field, he, sub_zero]
  field_simp

lemma abs_f_le (hb : d.Balanced) (t : ℝ) : |d.f t| ≤ d.B := by
  rw [d.f_c_eq_neg_sum_fract hb, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Int.fract_nonneg ((d.a i : ℝ)*t))]
  exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

/-- Cancel the pole by assigning the derivative of the balanced polynomial at one. -/
theorem continuation (hb : d.Balanced) {s : ℂ} (hs : 0 < s.re) :
    s * transform d.f s =
      Function.update (fun z => riemannZeta z * d.poly z) 1 (d.entropy : ℂ) s := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hu : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hd : DifferentiableOn ℂ (fun z => z * transform d.f z) U := by
    intro z hz
    have e := Profile.regular_abs d.measurable_f (fun t _ => d.abs_f_le hb t)
      d.f_c_eq_zero_on_Ioo_0_1 (s := z) hz
    exact (differentiableAt_id.mul e.2).differentiableWithinAt
  have hr : DifferentiableOn ℂ
      (Function.update (fun z => riemannZeta z * d.poly z) 1 (d.entropy : ℂ)) U := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ho.mem_nhds (show (1:ℂ) ∈ U by simp [U]))).mp
    refine ⟨?_, continuousAt_update_same.mpr (d.poly_limit hb)⟩
    intro z hz
    have h : z ≠ 1 := hz.2
    refine DifferentiableAt.differentiableWithinAt
      (((differentiableAt_riemannZeta h).mul (d.poly_deriv z).differentiableAt).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds h] with w hw using Function.update_of_ne hw _ _
  refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hr.analyticOnNhd ho) hu
    (show (2 : ℂ) ∈ U by simp [U]) ?_ (show s ∈ U from hs)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num))] with z hz
  change 1 < z.re at hz
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 : z ≠ 1 := by rintro rfl; simp at hz
  rw [Function.update_of_ne h1, d.dirichlet hz]
  field_simp

theorem strip_mellin (hb : d.Balanced) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin (fun t => (d.f t : ℂ)) (-s) =
      (riemannZeta s / s) * ∑ i, (d.c i : ℂ) * (d.a i : ℂ)^s := by
  have h := d.continuation hb hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [Function.update_of_ne h1] at h
  change transform d.f s = _ * d.poly s
  field_simp
  linear_combination h

end Floors

theorem Floors.loss_closed (d : Floors) (hb : d.Balanced) : loss d.h = d.entropy - Real.log 2 := by
  have h := d.continuation hb (s := 1) zero_lt_one
  rw [Function.update_self, one_mul] at h
  have e : transform d.h 1 = transform d.f 1 - transform g 1 := by
    simp only [transform, mellin, Floors.h, Complex.ofReal_sub, smul_sub]
    exact integral_sub (Profile.regular_abs d.measurable_f (fun t _ => d.abs_f_le hb t)
      d.f_c_eq_zero_on_Ioo_0_1 (s := 1) zero_lt_one).1 (g_profile.regular (s := 1) zero_lt_one).1
  apply Complex.ofReal_injective
  rw [← Profile.at_one, e, h, Profile.at_one, show loss g = Real.log 2 from integral_g_div_sq,
    Complex.ofReal_sub]

theorem Cert.eps_closed_form (d : Cert) : d.eps = d.entropy - Real.log 2 :=
  d.loss_closed d.balanced

theorem theorem1_spectral_lower_bound (d : Cert) (ρ : ℂ) (h : 0 < ρ.re) (h' : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    d.eps ^ ρ.re * d.K ^ (1-ρ.re) ≥ ρ.re * ‖mellin (fun t => (g t : ℂ)) (-ρ)‖ := by
  have e : transform d.f ρ = 0 := by
    rw [transform, d.strip_mellin d.balanced h h', hz, zero_div, zero_mul]
  have hM : transform d.h ρ = -transform g ρ := by
    unfold Floors.h
    rw [transform_sub d.f_profile g_profile h, e, zero_sub]
  have hh := d.h_profile.spectral h h'
  rw [hM, norm_neg] at hh
  exact hh

theorem theorem1_variational_lower_bound (d : Cert) (ρ : ℂ) (h : 0 < ρ.re) (h' : ρ.re < 1)
    (hz : riemannZeta ρ = 0) (X : ℝ) (hx : 0 < X) :
    d.eps + d.K / X ≥ ‖mellin (fun t => (g t : ℂ)) (-ρ)‖ *
      (ρ.re / (1-ρ.re)) ^ (1-ρ.re) * X ^ (ρ.re - 1) :=
  weighted_am_gm_cost h h' d.eps_bounds.1 d.K_nonneg hx (norm_nonneg _)
    (theorem1_spectral_lower_bound d ρ h h' hz)

end SpectralCost
