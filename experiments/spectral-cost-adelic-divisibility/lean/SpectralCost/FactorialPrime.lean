import SpectralCost.Certificate
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace SpectralCost
open Real

/-- A common denominator and the associated signed integral exponents. -/
structure Clearing (c : Cert) where
  D : ℕ
  pos : 0 < D
  d : c.ι → ℤ
  clears : ∀ i, (d i : ℝ) = D * (c.c i : ℝ)

namespace Clearing
variable {c : Cert}

theorem exists_clearing (c : Cert) : Nonempty (Clearing c) := by
  let D := ∏ i, (c.c i).den
  have he (i : c.ι) : ∃ z : ℤ, (z : ℝ) = D*(c.c i:ℝ) := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem (fun j => (c.c j).den) (Finset.mem_univ i)
    have hd : (0:ℝ) < (c.c i).den := by exact_mod_cast (c.c i).den_pos
    refine ⟨(c.c i).num*m, ?_⟩
    unfold D
    rw [hm, Rat.cast_def]
    push_cast
    field_simp
  choose d hd using he
  exact ⟨D, Finset.prod_pos (fun i _ => (c.c i).den_pos), d, hd⟩

def size (c : Cert) (n : ℕ) (i : c.ι) := ⌊(c.a i:ℝ) * n⌋₊

lemma size_le (n : ℕ) (i : c.ι) : size c n i ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (c.ale i))

variable (w : Clearing c)

def valuation (n p : ℕ) : ℤ :=
  ∑ i, w.d i * ((size c n i).factorial.factorization p : ℤ)

def primes (n : ℕ) := (Finset.Icc 1 n).filter Nat.Prime
def powers (n p : ℕ) := Finset.Icc 1 (Nat.log p n)

lemma mem_powers {n p j : ℕ} (hn : 0 < n) (hp : p.Prime) :
    j ∈ powers n p ↔ 1 ≤ j ∧ p^j ≤ n := by
  rw [powers, Finset.mem_Icc, Nat.le_log_iff_pow_le hp.one_lt hn.ne']

lemma floor_prime_power (n p j : ℕ) (i : c.ι) :
    (↑(size c n i / p^j):ℤ) = ⌊(c.a i:ℝ) * (n/(p:ℝ)^j)⌋ := by
  have h := c.apos i
  rw [size, Int.natCast_ediv, Int.natCast_floor_eq_floor (by positivity),
    ← mul_div_assoc, ← Nat.cast_pow, Int.floor_div_natCast]

theorem legendre (n p : ℕ) (hp : Nat.Prime p) :
    (w.valuation n p : ℝ) = w.D * ∑ j ∈ powers n p, c.f (n/(p:ℝ)^j) := by
  have he (i : c.ι) :
      (size c n i).factorial.factorization p = ∑ j ∈ powers n p, size c n i / p^j := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right (size_le n i)))]
    rw [powers, show Finset.Ico 1 (Nat.log p n + 1) = Finset.Icc 1 (Nat.log p n) by ext; simp]
  unfold valuation
  simp only [he, Int.cast_sum, Int.cast_mul, w.clears, Int.cast_natCast, Nat.cast_sum,
    Finset.mul_sum, Floors.f]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← floor_prime_power n p j i, Int.cast_natCast, mul_assoc]

theorem valuation_nonneg (n p : ℕ) (hp : Nat.Prime p) : 0 ≤ w.valuation n p := by
  have h : (0:ℝ) ≤ w.valuation n p := by
    rw [w.legendre _ _ hp]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => c.f_nonneg _)
  exact_mod_cast h

lemma legendre_tsum (n p : ℕ) (hn : 0 < n) (hp : Nat.Prime p) :
    (w.valuation n p:ℝ) = w.D * ∑' j : ℕ, c.f (n/(p:ℝ)^(j+1)) := by
  have he : ∀ j ∉ Finset.range (Nat.log p n), c.f (n/(p:ℝ)^(j+1)) = 0 := by
    intro j hj
    have e : n < p^(j+1) := (Nat.log_lt_iff_lt_pow hp.one_lt hn.ne').mp
      (by simp at hj; omega)
    have := hp.pos
    exact c.f_c_eq_zero_on_Ioo_0_1 _ ⟨by positivity, (div_lt_one (by positivity)).mpr
      (by exact_mod_cast e)⟩
  rw [w.legendre n p hp, tsum_eq_sum he, powers, show Finset.Icc 1 (Nat.log p n) =
    Finset.Ico 1 (Nat.log p n + 1) by ext; simp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [add_comm 1]

def ratio (n : ℕ) : ℚ := ∏ i, ((size c n i).factorial:ℚ) ^ w.d i
def N (n : ℕ) : ℕ := ∏ p ∈ primes n, p ^ (w.valuation n p).toNat

theorem N_pos (n : ℕ) : 0 < w.N n :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma factorial_decomp {m n : ℕ} (h : m ≤ n) :
    m.factorial = ∏ p ∈ primes n, p ^ m.factorial.factorization p := by
  have he : (∏ p ∈ m.factorial.primeFactors, p ^ m.factorial.factorization p) = m.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  refine he.symm.trans (Finset.prod_subset ?_ ?_)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, ?_⟩, hpr⟩
    by_contra! h'
    have hz := Nat.factorization_factorial_eq_zero_of_lt (lt_of_le_of_lt h h')
    exact Finsupp.mem_support_iff.mp hp hz
  · intro p _ hp
    rw [show m.factorial.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, pow_zero]

lemma prod_int_pow {ι : Type} [Fintype ι] (a : ℚ) (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i, a ^ f i = a ^ (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

theorem ratio_eq (n : ℕ) : w.ratio n = (w.N n : ℚ) := by
  have he (i : c.ι) : ((size c n i).factorial:ℚ) ^ w.d i =
      ∏ p ∈ primes n, (p:ℚ) ^ (w.d i * ((size c n i).factorial.factorization p:ℤ)) := by
    conv_lhs => rw [factorial_decomp (size_le n i)]
    rw [Nat.cast_prod, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_comm (w.d i), zpow_mul, zpow_natCast, Nat.cast_pow]
  unfold ratio N
  simp_rw [he]
  rw [Finset.prod_comm, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  rw [prod_int_pow _ (by exact_mod_cast hpr.ne_zero), Nat.cast_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (w.valuation_nonneg n p hpr)]
  rfl

theorem factorial_integer (n : ℕ) : ∃ m : ℕ, 0 < m ∧ w.ratio n = (m:ℚ) :=
  ⟨w.N n, w.N_pos n, w.ratio_eq n⟩

lemma log_N (n : ℕ) :
    Real.log (w.N n) = ∑ p ∈ primes n, (w.valuation n p:ℝ) * Real.log p := by
  unfold N
  rw [Nat.cast_prod, Real.log_prod (by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2.pos
    positivity)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.cast_pow, Real.log_pow, ← Int.cast_natCast,
    Int.toNat_of_nonneg (w.valuation_nonneg n p (Finset.mem_filter.mp hp).2)]

end Clearing


namespace Clearing
variable {c : Cert} (w : Clearing c)

lemma log_ratio (n : ℕ) :
    Real.log (w.N n) = w.D * ∑ i, (c.c i:ℝ) * Real.log (size c n i).factorial := by
  have he := congrArg (fun r : ℚ => Real.log (r:ℝ)) (w.ratio_eq n)
  simp only [ratio, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast] at he
  rw [← he, Real.log_prod, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.log_zpow, w.clears, mul_assoc]
  · intro i _
    exact zpow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _)

def primeSum (n : ℕ) := (1/(n:ℝ)) * ∑ p ∈ primes n, g (n/(p:ℝ)) * Real.log p

def powerSum (n : ℕ) := (1/(n:ℝ)) * ∑ p ∈ primes n,
  ∑ j ∈ powers n p, g (n/(p:ℝ)^j) * Real.log p

theorem prime_le_powers (n : ℕ) (hn : 0 < n) : primeSum n ≤ powerSum n := by
  unfold primeSum powerSum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
  obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
  have h1 := (mem_powers (j := 1) hn hpr).mpr
    ⟨le_rfl, by simpa using (Finset.mem_Icc.mp hp).2⟩
  simpa only [pow_one] using Finset.single_le_sum (f := fun j => g (n/(p:ℝ)^j) * Real.log p)
    (fun j _ => mul_nonneg (g_nonneg _) (Real.log_natCast_nonneg p)) h1

theorem powers_le_log (n : ℕ) (hn : 0 < n) :
    powerSum n ≤ Real.log (w.N n) / (w.D*n) := by
  have hd : (0:ℝ) < w.D := by exact_mod_cast w.pos
  have he : Real.log (w.N n) / (w.D*n) =
      (1/(n:ℝ)) * ∑ p ∈ primes n, ∑ j ∈ powers n p, c.f (n/(p:ℝ)^j) * Real.log p := by
    rw [w.log_N, ← div_div, Finset.sum_div]
    rw [one_div, inv_mul_eq_div]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [w.legendre _ _ (Finset.mem_filter.mp hp).2, ← Finset.sum_mul]
    field_simp
  rw [he, powerSum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
  have := (Finset.mem_filter.mp hp).2.pos
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (c.majorizes _ (by positivity)) (Real.log_natCast_nonneg p)

end Clearing

private def mainTerm (x : ℝ) := x*Real.log x - x

private lemma main_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*Real.log x ≤ mainTerm y - mainTerm x ∧
    mainTerm y - mainTerm x ≤ (y-x)*Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h' := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [Real.log_div hy.ne' hx.ne'] at h'
  have e := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp h)
  have e' := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp h')
  unfold mainTerm
  constructor <;> nlinarith

private lemma stirling_nat {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ Real.log m.factorial - mainTerm m ∧
    Real.log m.factorial - mainTerm m ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp [mainTerm]
  | succ m hm ih =>
    have hp : (0:ℝ) < m := by positivity
    have e := main_diff hp (by positivity : 0 < (m:ℝ)+1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul
      (by positivity) (by exact_mod_cast Nat.factorial_ne_zero _)]
    constructor <;> nlinarith

/-- Uniform floor error, including factors with factorial argument zero. -/
theorem stirling_uniform {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (hxn : x ≤ n) :
    |Real.log (Nat.factorial ⌊x⌋₊) - (x*Real.log x - x)| ≤ 3*Real.log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ 2*Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2*n by linarith)
  change |Real.log (Nat.factorial ⌊x⌋₊) - mainTerm x| ≤ _
  rw [abs_le]
  by_cases hx1 : x < 1
  · have hl := Real.log_nonpos hx.le hx1.le
    have hm := (main_diff hx zero_lt_one).2
    rw [Nat.floor_eq_zero.mpr hx1, Nat.factorial_zero, Nat.cast_one, Real.log_one]
    unfold mainTerm at *
    rw [Real.log_one] at hm
    constructor <;> nlinarith
  · have hm : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx.le).mpr (by push_cast; exact le_of_not_gt hx1)
    have hmp : (0:ℝ) < ⌊x⌋₊ := by positivity
    have e := main_diff hmp hx
    have f := stirling_nat hm
    have l := Real.log_natCast_nonneg ⌊x⌋₊
    have l' := Real.log_nonneg (le_of_not_gt hx1)
    have a := Nat.floor_le hx.le
    have b := Nat.lt_floor_add_one x
    have c := Real.log_le_log hx (show x ≤ 2*n by linarith)
    have d := Real.log_le_log hmp a
    constructor <;> nlinarith

theorem smith_pressure_le_avg_val {r p : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime p) (a : Fin r → ℕ) :
    -Real.log ((1/(r:ℝ)) * ∑ i, (p:ℝ)^(-(a i:ℤ))) ≤
      (Real.log p / r) * ∑ i, (a i:ℝ) := by
  have h := hp.pos
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have he := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin r => 1/(r:ℝ))
    (p := fun i => (p:ℝ)^(-(a i:ℤ))) (fun _ _ => by positivity)
    (by simp [hr']) (fun _ _ => by show (0:ℝ) < _; positivity)
  simp only [smul_eq_mul, Real.log_zpow, Int.cast_neg, Int.cast_natCast,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib] at he
  linear_combination he


namespace Clearing
variable {c : Cert} (w : Clearing c)

private lemma main_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ i, (c.c i:ℝ) * mainTerm ((c.a i:ℝ)*n) = n*c.entropy := by
  have he (i : c.ι) :
      (c.c i:ℝ) * mainTerm ((c.a i:ℝ)*n) =
      n * ((c.c i:ℝ) * c.a i * Real.log (c.a i)) +
      (c.c i:ℝ) * c.a i * (n * Real.log n - n) := by
    rw [mainTerm, Real.log_mul (c.apos i).ne' (by positivity)]
    ring
  simp_rw [he]
  have hb := c.balanced
  unfold Floors.Balanced at hb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hb, zero_mul, add_zero]
  rfl

theorem stirling_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (w.N n) / (w.D*n) ≤ Real.log 2 + c.eps +
      3*c.B * Real.log (2*n) / n := by
  have hd : (0:ℝ) < w.D := by exact_mod_cast w.pos
  have h (i : c.ι) : (c.c i:ℝ) * Real.log (size c n i).factorial ≤
      (c.c i:ℝ) * mainTerm ((c.a i:ℝ)*n) + |(c.c i:ℝ)| * (3*Real.log (2*n)) := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (stirling_uniform hn
      (mul_pos (c.apos i) (by positivity))
      (mul_le_of_le_one_left (by positivity) (c.ale i))) (abs_nonneg _)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, main_sum hn, ← Finset.sum_mul] at he
  rw [w.log_ratio, mul_div_mul_left _ _ hd.ne', c.eps_closed_form]
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ))).trans_eq
  unfold Floors.B
  field_simp
  ring

theorem chebyshev_bound (n : ℕ) (hn : 1 ≤ n) :
    primeSum n ≤ powerSum n ∧
    powerSum n ≤ Real.log (w.N n) / (w.D*n) ∧
    Real.log (w.N n) / (w.D*n) ≤ Real.log 2 + c.eps + 3*c.B * Real.log (2*n) / n :=
  ⟨prime_le_powers n hn, w.powers_le_log n hn, w.stirling_upper n hn⟩

end Clearing

end SpectralCost
