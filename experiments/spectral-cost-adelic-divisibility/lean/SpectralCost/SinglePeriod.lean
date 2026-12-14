import SpectralCost.Certificate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
namespace SpectralCost
open ArithmeticFunction MeasureTheory

def G (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (moebius n : ℝ) * g (u/n)

lemma G_expand {u : ℝ} {N : ℕ} (h : u ≤ N) :
    G u = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (u/n) := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right
    (show ⌊u⌋₊ ≤ N by simpa using Nat.floor_mono h)) ?_
  intro n hn h'
  obtain ⟨hn, _⟩ := Finset.mem_Icc.mp hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : u < n := Nat.lt_of_floor_lt (by by_contra! h; exact h' (Finset.mem_Icc.mpr ⟨hn,h⟩))
  rw [g_eq_zero_of_le_one _ ((div_le_one hp).mpr he.le), mul_zero]

lemma G_zero {u : ℝ} (h : u ≤ 1) : G u = 0 := by
  rw [G_expand (N := 1) (by simpa)]
  simp [g_eq_zero_of_le_one _ h]

private lemma mobius_sum (k : ℕ) :
    ∑ d ∈ k.divisorsAntidiagonal, (moebius d.1 : ℝ) = if k = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a : ℝ))]
  have e := congrArg (fun f : ArithmeticFunction ℝ => f k) coe_moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, intCoe_apply, one_apply] using e

theorem mobius_inversion (t : ℝ) (ht : 0 < t) :
    g t = ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, G (t/m) := by
  let S := Finset.Icc 1 ⌊t⌋₊
  calc
    _ = ∑ k ∈ S, ∑ d ∈ k.divisorsAntidiagonal, (moebius d.1 : ℝ) * g (t/k) := by
      simp only [← Finset.sum_mul, mobius_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      simp only [S, Finset.mem_Icc, le_refl, true_and, Nat.le_floor_iff ht.le, Nat.cast_one]
      split
      · simp
      · rename_i h; exact g_eq_zero_of_le_one _ (le_of_not_ge h)
    _ = _ := by
      unfold G
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun a _ => ⟨a.2.2,a.2.1⟩) (fun b _ => ⟨b.2*b.1,b.2,b.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k,n,m⟩ h
        simp only [Finset.mem_sigma, S, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
        obtain ⟨⟨_,hk⟩,rfl,h0⟩ := h
        have hn : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
        have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
        refine ⟨⟨hm, (Nat.le_mul_of_pos_left _ hn).trans hk⟩, hn, ?_⟩
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
        exact_mod_cast (Nat.le_floor_iff ht.le).mp hk
      · rintro ⟨m,n⟩ h
        simp only [Finset.mem_sigma, S, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
        obtain ⟨⟨hm,_⟩,hn,h⟩ := h
        have h0 := Nat.mul_pos hn hm
        refine ⟨⟨h0, (Nat.le_floor_iff ht.le).mpr ?_⟩,trivial,h0.ne'⟩
        rw [Nat.cast_mul]
        exact (le_div_iff₀ (by positivity)).mp ((Nat.le_floor_iff (by positivity)).mp h)
      · rintro ⟨k,n,m⟩ h
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h
        simp [h.2.1]
      · intros; rfl
      · rintro ⟨k,n,m⟩ h
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h
        simp [← h.2.1, div_div, mul_comm]

lemma inversion_to {t : ℝ} (ht : 0 < t) {N : ℕ} (h : t ≤ N) :
    g t = ∑ m ∈ Finset.Icc 1 N, G (t/m) := by
  rw [mobius_inversion t ht]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right
    (show ⌊t⌋₊ ≤ N by simpa using Nat.floor_mono h)) ?_
  intro m hm hm'
  have hp := (Finset.mem_Icc.mp hm).1
  apply G_zero
  rw [div_le_one (by positivity)]
  exact le_of_not_ge fun e => hm' (Finset.mem_Icc.mpr ⟨hp,(Nat.le_floor_iff ht.le).mpr e⟩)

def G_slope (k : ℕ) := G (k+1) - G k
def P (T : ℕ) := ∑ k ∈ Finset.Ico 1 T, max (G_slope k) 0
def Q (T : ℕ) := ∑ k ∈ Finset.Ico 1 T, max (-G_slope k) 0
def V (T : ℕ) := P T + Q T

lemma P_nonneg (T : ℕ) : 0 ≤ P T := Finset.sum_nonneg fun _ _ => le_max_right _ _
lemma Q_nonneg (T : ℕ) : 0 ≤ Q T := Finset.sum_nonneg fun _ _ => le_max_right _ _
lemma V_nonneg (T : ℕ) : 0 ≤ V T := add_nonneg (P_nonneg T) (Q_nonneg T)

theorem V_eq (T : ℕ) : V T = ∑ k ∈ Finset.Ico 1 T, |G_slope k| := by
  rw [V,P,Q,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by grind

private lemma hinge {u : ℝ} {k n a : ℕ} (hn : 0 < n)
    (hu : (k : ℝ) ≤ u) (hu' : u ≤ k+1) :
    max (u/n - a) 0 = max ((k:ℝ)/n - a) 0 + (u-k) * (if a*n ≤ k then 1/(n:ℝ) else 0) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  split
  · rename_i h
    have e : (a:ℝ)*n ≤ k := by exact_mod_cast h
    rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hp).mpr (e.trans hu))),
      max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hp).mpr e))]
    ring
  · rename_i h
    have e : (k:ℝ)+1 ≤ (a:ℝ)*n := by exact_mod_cast (show k+1 ≤ a*n by omega)
    rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (hu'.trans e))),
      max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (hu.trans (hu'.trans e))))]
    ring

def slopeTerm (k n : ℕ) : ℝ :=
  if n ≤ k/2 then (if n ≤ k/4 then 0 else -(moebius n : ℝ)/n)
  else if n ≤ k then 2*(moebius n : ℝ)/n else 0

lemma linear_piece {k : ℕ} {u : ℝ} (hu : (k:ℝ) ≤ u) (hu' : u ≤ k+1) :
    G u = G k + (u-k) * ∑ n ∈ Finset.Icc 1 (k+1), slopeTerm k n := by
  rw [G_expand (N := k+1) (by push_cast; exact hu'),
    G_expand (u := (k:ℝ)) (N := k+1) (by push_cast; linarith), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : 0 < n := (Finset.mem_Icc.mp hn).1
  have e (a : ℕ) := hinge (a := a) h hu hu'
  have e1 := e 1
  have e2 := e 2
  have e4 := e 4
  push_cast at e1 e2 e4
  unfold g slopeTerm
  rw [e1,e2,e4]
  split_ifs <;> first | omega | ring

lemma slope_sum (k : ℕ) : G_slope k = ∑ n ∈ Finset.Icc 1 (k+1), slopeTerm k n := by
  rw [G_slope, linear_piece (k := k) (by linarith) le_rfl]
  ring

theorem G_piecewise_linear {k : ℕ} {u : ℝ} (hu : (k:ℝ) ≤ u) (hu' : u ≤ k+1) :
    G u = G k + (u-k) * G_slope k := by rw [slope_sum, linear_piece hu hu']


/-- The two cumulative variations are constant beyond the truncation point. -/
def variation (T : ℕ) (s x : ℝ) :=
  ∑ k ∈ Finset.Ico 1 T, max (s * G_slope k) 0 * min 1 (max 0 (x-k))

lemma variation_mono (T : ℕ) (s : ℝ) : Monotone (variation T s) := by
  intro x y h
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))) (le_max_right _ _)

lemma variation_zero (T : ℕ) (s : ℝ) {x : ℝ} (hx : x ≤ 1) : variation T s x = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have h : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
  simp [max_eq_left (sub_nonpos.mpr (hx.trans h))]

lemma variation_top {T : ℕ} (s : ℝ) {x : ℝ} (hx : T ≤ x) :
    variation T s x = ∑ k ∈ Finset.Ico 1 T, max (s * G_slope k) 0 := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : (k : ℝ)+1 ≤ T := by exact_mod_cast (Finset.mem_Ico.mp hk).2
  rw [min_eq_left (le_max_of_le_right (by linarith : 1 ≤ x-k)), mul_one]

lemma variation_diff (T : ℕ) (hT : 1 ≤ T) (x : ℝ) (hx : x ≤ T) :
    variation T 1 x - variation T (-1) x = G x := by
  induction T, hT using Nat.le_induction generalizing x with
  | base =>
    have : x ≤ 1 := by simpa using hx
    simp [variation_zero _ _ this, G_zero this]
  | succ T hT ih =>
    rw [variation, variation, Finset.sum_Ico_succ_top hT, Finset.sum_Ico_succ_top hT,
      add_sub_add_comm, ← sub_mul, one_mul, neg_one_mul,
      show max (G_slope T) 0 - max (-G_slope T) 0 = G_slope T by grind]
    by_cases h : x ≤ T
    · simpa [variation, max_eq_left (sub_nonpos.mpr h)] using ih x h
    · have h' := le_of_not_ge h
      push_cast at hx
      rw [max_eq_right (sub_nonneg.mpr h'), min_eq_right (by linarith : x-T ≤ 1)]
      have e := ih T le_rfl
      rw [variation_top _ le_rfl, variation_top _ le_rfl] at e
      change variation T 1 x - variation T (-1) x + _ = _
      rw [variation_top _ h', variation_top _ h', e, G_piecewise_linear h' hx, mul_comm (G_slope T)]

namespace Grid

def slopeQ (k : ℕ) : ℚ := ∑ n ∈ Finset.Icc 1 (k+1),
  if n ≤ k/2 then (if n ≤ k/4 then 0 else -(moebius n : ℚ)/n)
  else if n ≤ k then 2*(moebius n : ℚ)/n else 0

def varQ (T : ℕ) (s x : ℚ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 T, max (s * slopeQ k) 0 * min 1 (max 0 (x-k))

lemma cast_varQ (T : ℕ) (s x : ℚ) : (varQ T s x : ℝ) = variation T s x := by
  have e (k : ℕ) : (slopeQ k : ℝ) = G_slope k := by
    rw [slope_sum, slopeQ]
    simp [slopeTerm, apply_ite Rat.cast]
  simp [varQ, variation, e]

/-- Mass of the interval [L/(k+1), L/k] with the chosen sign. -/
def mass (T L : ℕ) (s : ℚ) (k : ℕ) : ℚ :=
  varQ T s (L/k) - varQ T s (L/(k+1))

lemma cast_mass (T L : ℕ) (s : ℚ) (k : ℕ) :
    (mass T L s k : ℝ) = variation T s (L/k) - variation T s (L/(k+1)) := by
  simp [mass, cast_varQ]

lemma mass_nonneg (T L : ℕ) (s : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (mass T L s k : ℝ) := by
  rw [cast_mass]
  exact sub_nonneg.mpr (variation_mono _ _ (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (by linarith)))

lemma telescope {L : ℕ} (hL : 1 ≤ L) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 L, (f k - f (k+1)) = f 1 - f L := by
  simp_rw [← neg_sub (f (_+1)) (f _)]
  rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub f hL, neg_sub]

lemma mass_sum {T L : ℕ} (hT : 1 ≤ T) (hL : T ≤ L) (s : ℚ) :
    ∑ k ∈ Finset.Ico 1 L, (mass T L s k : ℝ) =
    ∑ k ∈ Finset.Ico 1 T, max ((s:ℝ)*G_slope k) 0 := by
  have hp := hT.trans hL
  have hn : (L:ℝ) ≠ 0 := by positivity
  simp only [cast_mass, ← Nat.cast_succ]
  rw [telescope hp (fun k => variation T s (L/(k:ℝ)))]
  simp [div_self hn, variation_zero _ _ le_rfl, variation_top _ (Nat.cast_le.mpr hL)]

def step (L k : ℕ) (x : ℝ) : ℝ := if (L:ℝ) ≤ k*x then 1 else 0

lemma floor_steps {t : ℝ} {k L T : ℕ} (hk : 1 ≤ k) (h : k ≤ L) (ht : 0 < t)
    (ht' : t ≤ T) :
    (⌊((k:ℝ)/L)*t⌋ : ℝ) = ∑ m ∈ Finset.Icc 1 T, step L k (t/m) := by
  have hp := hk.trans h
  have hn : 0 < (k:ℝ)/L*t := by positivity
  have hl : ⌊(k:ℝ)/L*t⌋₊ ≤ T := by
    apply Nat.floor_le_of_le
    exact (mul_le_of_le_one_left ht.le ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr h))).trans ht'
  have e : (Finset.Icc 1 T).filter (fun (m : ℕ) => (L:ℝ) ≤ k*(t/m)) =
      Finset.Icc 1 ⌊(k:ℝ)/L*t⌋₊ := by
    ext m
    by_cases hm : 1 ≤ m
    · have he : (L:ℝ) ≤ k*(t/m) ↔ (m:ℝ) ≤ (k:ℝ)/L*t := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
          le_div_iff₀ (by positivity), mul_comm (L:ℝ)]
      simp only [Finset.mem_filter, Finset.mem_Icc, hm, true_and, he, ← Nat.le_floor_iff hn.le]
      omega
    · simp [hm]
  rw [← Int.natCast_floor_eq_floor hn.le, Int.cast_natCast]
  unfold step
  rw [Finset.sum_boole, e, Nat.card_Icc]
  simp

lemma cell_bounds {T L k : ℕ} (hk : 1 ≤ k) (s : ℚ) (x : ℝ) :
    let a := variation T s
    let d := min (a x) (a (L/k)) - min (a x) (a (L/(k+1)))
    (mass T L s k : ℝ) * step L k x ≤ d ∧
    d ≤ (mass T L s k : ℝ) * step L (k+1) x := by
  have h := mass_nonneg T L s hk
  rw [cast_mass] at h
  have m := variation_mono T s
  simp only [step, Nat.cast_add, Nat.cast_one, cast_mass]
  split_ifs with h1 h2 h2
  · have e := m ((div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr (by linarith : (L:ℝ) ≤ x*k))
    grind
  · have hx : 0 ≤ x := nonneg_of_mul_nonneg_right
      ((Nat.cast_nonneg L).trans h1) (by positivity : (0:ℝ) < k)
    nlinarith
  · grind
  · have e := m ((le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
      (by linarith : x*(k+1) ≤ (L:ℝ)))
    grind


def edge (T L : ℕ) (s : ℚ) (k : ℕ) (x : ℝ) :=
  min (variation T s x) (variation T s (L/k))

lemma edge_sum {T L : ℕ} (hT : 1 ≤ T) (hL : T ≤ L) (s : ℚ) {x : ℝ} (hx : x ≤ T) :
    ∑ k ∈ Finset.Ico 1 L, (edge T L s k x - edge T L s (k+1) x) = variation T s x := by
  have hp := hT.trans hL
  have hn : (L:ℝ) ≠ 0 := by positivity
  have h : variation T s x ≤ variation T s L := variation_mono _ _ (hx.trans (Nat.cast_le.mpr hL))
  have h0 : 0 ≤ variation T s x := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (le_max_right _ _) (le_min zero_le_one (le_max_left _ _))
  rw [telescope hp (fun k => edge T L s k x)]
  simp [edge, div_self hn, variation_zero _ _ le_rfl, min_eq_left h, min_eq_right h0]

lemma edge_eq {T L k q m : ℕ} (hT : 1 ≤ T) (hl : L = q*T) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (s : ℚ) :
    (mass T L s k : ℝ) * step L k (T/m) =
      edge T L s k (T/m) - edge T L s (k+1) (T/m) := by
  have hp : (0:ℝ) < T := by positivity
  have hn := mass_nonneg T L s hk
  rw [cast_mass] at hn
  simp only [edge, step, Nat.cast_add, Nat.cast_one, cast_mass]
  split
  · rename_i h
    have e := variation_mono T s ((div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
      (by linarith : (L:ℝ) ≤ T/m*k))
    grind
  · rename_i h
    have hq : k < q*m := by
      rw [hl, Nat.cast_mul, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm] at h
      exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_not_ge h) hp.le)
    have h' : (k:ℝ) + 1 ≤ q*m := by exact_mod_cast hq
    have ex : (T:ℝ)/m ≤ L/(k+1) := by
      rw [hl, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e := variation_mono T s ex
    grind

def rounded (T L : ℕ) (s : ℚ) (δ : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.Ico 1 L, (mass T L s k : ℝ) * ⌊((↑(k+δ):ℝ)/L)*t⌋

def term (T L : ℕ) (s : ℚ) (δ : ℕ) (t : ℝ) (m : ℕ) :=
  ∑ k ∈ Finset.Ico 1 L, (mass T L s k : ℝ) * step L (k+δ) (t/m)

lemma round_sum {T L δ : ℕ} (hd : δ ≤ 1) (s : ℚ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ T) :
    rounded T L s δ t = ∑ m ∈ Finset.Icc 1 T, term T L s δ t m := by
  unfold rounded term
  rw [Finset.sum_comm (s := Finset.Icc 1 T)]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  rw [floor_steps (k := k+δ) (by omega) (by omega) ht ht', Finset.mul_sum]

lemma round_bounds {T L : ℕ} (hT : 1 ≤ T) (hL : T ≤ L) (s : ℚ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ T) :
    rounded T L s 0 t ≤ ∑ m ∈ Finset.Icc 1 T, variation T s (t/m) ∧
    ∑ m ∈ Finset.Icc 1 T, variation T s (t/m) ≤ rounded T L s 1 t := by
  rw [round_sum (by decide : 0 ≤ 1) s ht ht', round_sum le_rfl s ht ht']
  have aux (m : ℕ) (hm : m ∈ Finset.Icc 1 T) :
      term T L s 0 t m ≤ variation T s (t/m) ∧ variation T s (t/m) ≤ term T L s 1 t m := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    rw [← edge_sum hT hL s ((div_le_self ht.le hm').trans ht')]
    constructor
    · refine Finset.sum_le_sum fun k hk => ?_
      simpa only [edge, Nat.cast_add, Nat.cast_one, Nat.add_zero] using
        (cell_bounds (T := T) (L := L) (Finset.mem_Ico.mp hk).1 s (t/m)).1
    · refine Finset.sum_le_sum fun k hk => ?_
      simpa only [edge, Nat.cast_add, Nat.cast_one] using
        (cell_bounds (T := T) (L := L) (Finset.mem_Ico.mp hk).1 s (t/m)).2
  exact ⟨Finset.sum_le_sum fun m hm => (aux m hm).1, Finset.sum_le_sum fun m hm => (aux m hm).2⟩

lemma round_exact {T L q : ℕ} (hT : 1 ≤ T) (hL : T ≤ L) (hl : L = q*T) (s : ℚ) :
    rounded T L s 0 T = ∑ m ∈ Finset.Icc 1 T, variation T s (T/m) := by
  rw [round_sum (by decide : 0 ≤ 1) s (by positivity) le_rfl]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hp := (Finset.mem_Icc.mp hm).1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hp
  rw [← edge_sum hT hL s (div_le_self (by positivity : (0:ℝ) ≤ T) hm')]
  exact Finset.sum_congr rfl fun k hk => edge_eq hT hl (Finset.mem_Ico.mp hk).1 hp s

lemma inversion_split {T : ℕ} (hT : 1 ≤ T) {t : ℝ} (ht : 0 < t) (ht' : t ≤ T) :
    g t = (∑ m ∈ Finset.Icc 1 T, variation T 1 (t/m)) -
      ∑ m ∈ Finset.Icc 1 T, variation T (-1) (t/m) := by
  rw [inversion_to ht ht', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => (variation_diff T hT _ ?_).symm
  exact (div_le_self ht.le (by exact_mod_cast (Finset.mem_Icc.mp hm).1)).trans ht'

def raw (T L : ℕ) (t : ℝ) := rounded T L 1 1 t - rounded T L (-1) 0 t
def width (T L : ℕ) (t : ℝ) :=
  (rounded T L 1 1 t - rounded T L 1 0 t) + (rounded T L (-1) 1 t - rounded T L (-1) 0 t)

theorem raw_sandwich {T L : ℕ} (hT : 1 ≤ T) (hL : T ≤ L) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ T) : g t ≤ raw T L t ∧ raw T L t - g t ≤ width T L t := by
  have hp := round_bounds hT hL 1 ht ht'
  have hn := round_bounds hT hL (-1) ht ht'
  norm_num only [Rat.cast_one, Rat.cast_neg] at hp hn
  rw [inversion_split hT ht ht', raw, width]
  constructor <;> linarith

lemma round_cancel {T L q : ℕ} (hT : 4 ≤ T) (hL : T ≤ L) (hl : L = q*T) :
    rounded T L 1 0 T = rounded T L (-1) 0 T := by
  have h : 1 ≤ T := by omega
  rw [round_exact h hL hl, round_exact h hL hl]
  norm_num only [Rat.cast_one, Rat.cast_neg]
  exact sub_eq_zero.mp ((inversion_split h (by positivity) le_rfl).symm.trans
    (g_eq_zero_of_ge_four _ (by exact_mod_cast hT)))


variable {T q L : ℕ}

lemma mass_pos_sum (hT : 1 ≤ T) (hL : T ≤ L) :
    ∑ k ∈ Finset.Ico 1 L, (mass T L 1 k : ℝ) = P T := by
  simpa [P] using mass_sum hT hL 1

lemma mass_neg_sum (hT : 1 ≤ T) (hL : T ≤ L) :
    ∑ k ∈ Finset.Ico 1 L, (mass T L (-1) k : ℝ) = Q T := by
  simpa [Q] using mass_sum hT hL (-1)

def delta (T q : ℕ) : ℚ :=
  (∑ k ∈ Finset.Ico 1 (q*T), mass T (q*T) 1 k * ((k:ℚ)+1)/q) -
    ∑ k ∈ Finset.Ico 1 (q*T), mass T (q*T) (-1) k * k/q

lemma delta_bounds (hT : 4 ≤ T) (hq : 1 ≤ q) :
    -Q T ≤ (delta T q : ℝ) ∧ (delta T q : ℝ) ≤ P T := by
  have hp : 1 ≤ T := by omega
  have hl := Nat.le_mul_of_pos_left T hq
  have h := round_cancel hT hl rfl
  have he (k : ℕ) : (k : ℝ)/(↑(q*T):ℝ)*T = k/q := by push_cast; field_simp
  simp only [rounded, Nat.add_zero, he] at h
  have hu (k : ℕ) : ((k:ℝ)+1)/q ≤ ⌊(k:ℝ)/q⌋+1 := by
    have e := (div_lt_iff₀ (by positivity : 0 < (q:ℝ))).mp (Int.lt_floor_add_one ((k:ℝ)/q))
    have i : (k:ℤ) < (⌊(k:ℝ)/q⌋+1)*q := by exact_mod_cast e
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show (k:ℤ)+1 ≤ (⌊(k:ℝ)/q⌋+1)*q by omega)
  have aux (s : ℚ) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
      let a := ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ)*((k:ℝ)+δ)/q
      let b := ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ)*⌊(k:ℝ)/q⌋
      b ≤ a ∧ a ≤ b + ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ) := by
    dsimp only
    rw [← Finset.sum_add_distrib]
    constructor
    · refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((Int.floor_le _).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity)))
        (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1)
    · refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_div_assoc, ← mul_add_one]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (hu k))
        (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1)
  have h1 := aux 1 1 zero_le_one le_rfl
  have h2 := aux (-1) 0 le_rfl zero_le_one
  simp only [add_zero, mass_pos_sum hp hl, mass_neg_sum hp hl] at h1 h2
  unfold delta
  push_cast
  constructor <;> linarith

lemma delta_one (hT : 4 ≤ T) : (delta T 1 : ℝ) = P T := by
  have hp : 1 ≤ T := by omega
  have h := round_cancel hT le_rfl (q := 1) (one_mul T).symm
  have he (k : ℕ) : (k : ℝ)/T*T = k := div_mul_cancel₀ _ (by positivity)
  simp only [rounded, Nat.add_zero, he, Int.floor_natCast, Int.cast_natCast] at h
  unfold delta
  simp only [one_mul, Nat.cast_one, div_one, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_add, Rat.cast_natCast, mul_add, mul_one, Finset.sum_add_distrib]
  rw [h, mass_pos_sum hp le_rfl]
  ring

abbrev Idx (L : ℕ) := ↥(Finset.Ico 1 L)

def core (hT : 4 ≤ T) (hq : 1 ≤ q) : Floors where
  ι := Option (Idx (q*T) ⊕ Idx (q*T))
  a := fun i => match i with
    | none => 1/T
    | some (.inl k) => ((k.val:ℚ)+1)/(q*T)
    | some (.inr k) => (k.val:ℚ)/(q*T)
  c := fun i => match i with
    | none => -delta T q
    | some (.inl k) => mass T (q*T) 1 k
    | some (.inr k) => -mass T (q*T) (-1) k
  pos := by
    rintro (_|⟨k|k⟩)
    · dsimp; positivity
    · dsimp; positivity
    · have h := (Finset.mem_Ico.mp k.property).1
      dsimp; positivity
  small := by
    rintro (_|⟨k|k⟩)
    · dsimp; rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ T by omega)
    · dsimp; rw [div_le_one (by positivity)]; exact_mod_cast (Finset.mem_Ico.mp k.property).2
    · dsimp; rw [div_le_one (by positivity)]; exact_mod_cast (Finset.mem_Ico.mp k.property).2.le

lemma core_sum (hT : 4 ≤ T) (hq : 1 ≤ q) (F : ℝ → ℝ → ℝ) :
    let d := core hT hq
    (∑ i, F (d.a i) (d.c i)) = F (1/T) (-(delta T q : ℝ)) +
      ((∑ k ∈ Finset.Ico 1 (q*T), F ((k+1)/(q*T)) (mass T (q*T) 1 k)) +
       ∑ k ∈ Finset.Ico 1 (q*T), F (k/(q*T)) (-(mass T (q*T) (-1) k : ℝ))) := by
  dsimp only [core]
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [Rat.cast_div, Rat.cast_one,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_neg]
  congr 1
  congr 1 <;> symm <;> apply Finset.sum_subtype <;> intro k <;> rfl

lemma core_f (hT : 4 ≤ T) (hq : 1 ≤ q) (t : ℝ) :
    (core hT hq).f t = raw T (q*T) t - delta T q * ⌊t/T⌋ := by
  rw [Floors.f, core_sum hT hq (fun a c => c * ⌊a*t⌋)]
  simp only [raw, rounded, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.add_zero, neg_mul,
    Finset.sum_neg_distrib, one_div, inv_mul_eq_div]
  ring

lemma core_balanced (hT : 4 ≤ T) (hq : 1 ≤ q) : (core hT hq).Balanced := by
  rw [Floors.Balanced, core_sum hT hq (fun a c => c*a)]
  simp only [delta, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
    Rat.cast_one, Rat.cast_natCast, neg_mul, Finset.sum_neg_distrib, ← mul_div_assoc,
    ← div_div, mul_one, ← Finset.sum_div, neg_div]
  ring

lemma core_clears (hT : 4 ≤ T) (hq : 1 ≤ q) : (core hT hq).Clears (↑(q*T) : ℝ) := by
  rintro (_|⟨k|k⟩)
  · refine ⟨q, ?_⟩; simp [core]; field_simp
  · refine ⟨k.val+1, ?_⟩; simp [core]; field_simp
  · refine ⟨k.val, ?_⟩; simp [core]; field_simp

lemma core_K (hT : 4 ≤ T) (hq : 1 ≤ q) :
    (core hT hq).K = delta T q - P T + Q T := by
  have hp : 1 ≤ T := by omega
  have hl := Nat.le_mul_of_pos_left T hq
  rw [Floors.K, core_sum hT hq (fun _ c => c)]
  simp only [Finset.sum_neg_distrib, mass_pos_sum hp hl, mass_neg_sum hp hl]
  ring

lemma core_B (hT : 4 ≤ T) (hq : 1 ≤ q) : (core hT hq).B ≤ 2*V T := by
  have hp : 1 ≤ T := by omega
  have hl := Nat.le_mul_of_pos_left T hq
  have e (s : ℚ) : ∑ k ∈ Finset.Ico 1 (q*T), |(mass T (q*T) s k : ℝ)| =
      ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ) :=
    Finset.sum_congr rfl fun k hk => abs_of_nonneg (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1)
  rw [Floors.B, core_sum hT hq (fun _ c => |c|)]
  simp only [abs_neg, e, mass_pos_sum hp hl, mass_neg_sum hp hl, V]
  have h := delta_bounds hT hq
  have hn := P_nonneg T
  have hm := Q_nonneg T
  cases le_total 0 (delta T q : ℝ) with
  | inl h' => rw [abs_of_nonneg h']; linarith
  | inr h' => rw [abs_of_nonpos h']; linarith


lemma core_bounds (hT : 4 ≤ T) (hq : 1 ≤ q) (t : ℝ) :
    -V T ≤ (core hT hq).f t ∧ (core hT hq).f t ≤ V T := by
  have hp : 1 ≤ T := by omega
  have hl := Nat.le_mul_of_pos_left T hq
  have aux (s : ℚ) (a : ℕ → ℝ) :
      0 ≤ ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ) * Int.fract (a k*t) ∧
      ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ) * Int.fract (a k*t) ≤
        ∑ k ∈ Finset.Ico 1 (q*T), (mass T (q*T) s k : ℝ) := by
    exact ⟨Finset.sum_nonneg fun k hk => mul_nonneg (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1)
        (Int.fract_nonneg _),
      Finset.sum_le_sum fun k hk => mul_le_of_le_one_right
        (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1) (Int.fract_lt_one _).le⟩
  have a := aux 1 (fun k => ((k:ℝ)+1)/(q*T))
  have b := aux (-1) (fun k => (k:ℝ)/(q*T))
  rw [mass_pos_sum hp hl] at a
  rw [mass_neg_sum hp hl] at b
  have d := delta_bounds hT hq
  have e := mul_le_mul_of_nonneg_right d.1 (Int.fract_nonneg ((1/(T:ℝ))*t))
  have f := mul_le_mul_of_nonneg_right d.2 (Int.fract_nonneg ((1/(T:ℝ))*t))
  have g := mul_le_of_le_one_right (P_nonneg T) (Int.fract_lt_one ((1/(T:ℝ))*t)).le
  have j := mul_le_of_le_one_right (Q_nonneg T) (Int.fract_lt_one ((1/(T:ℝ))*t)).le
  rw [(core hT hq).f_c_eq_neg_sum_fract (core_balanced hT hq),
    core_sum hT hq (fun a c => c * Int.fract (a*t)), V]
  simp only [neg_mul, Finset.sum_neg_distrib]
  constructor <;> linarith

lemma core_near (hT : 4 ≤ T) (hq : 1 ≤ q) (t : ℝ) (ht : t ∈ Set.Ioo 0 (T:ℝ)) :
    g t ≤ (core hT hq).f t ∧ (core hT hq).h t ≤ width T (q*T) t := by
  rw [Floors.h, core_f, Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ht.1.le (by positivity), (div_lt_one (by positivity)).mpr ht.2⟩,
    Int.cast_zero, mul_zero, sub_zero]
  exact raw_sandwich (by omega) (Nat.le_mul_of_pos_left _ hq) ht.1 ht.2.le


end Grid


open Grid

variable {T : ℕ}

theorem singlePeriod_balanced (hT : 4 ≤ T) : (core hT (le_refl 1)).Balanced :=
  core_balanced hT le_rfl

theorem singlePeriod_majorizes (hT : 4 ≤ T) (t : ℝ) (ht : 0 < t) :
    g t ≤ (core hT (le_refl 1)).f t := by
  apply (core hT (le_refl 1)).periodicity_reduction (singlePeriod_balanced hT)
    (L := T) _ (by exact_mod_cast hT) (fun x hx => (core_near hT le_rfl x hx).1) t ht
  simpa using core_clears hT (le_refl 1)

def c_T (T : ℕ) (hT : 4 ≤ T) : Cert :=
  ⟨core hT (le_refl 1), singlePeriod_balanced hT, singlePeriod_majorizes hT⟩

theorem singlePeriod_B_le (hT : 4 ≤ T) : (c_T T hT).B ≤ 2*V T := core_B hT le_rfl

theorem singlePeriod_K_eq (hT : 4 ≤ T) : (c_T T hT).K = Q T := by
  change (core hT (le_refl 1)).K = _
  rw [core_K, delta_one hT, sub_self, zero_add]

theorem singlePeriod_K_le (hT : 4 ≤ T) : (c_T T hT).K ≤ V T := by
  rw [singlePeriod_K_eq, V]; exact le_add_of_nonneg_left (P_nonneg T)

def H (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, (1:ℝ)/j

lemma H_nonneg (k : ℕ) : 0 ≤ H k := Finset.sum_nonneg (by intros; positivity)
lemma H_mono : Monotone H := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.Icc_subset_Icc_right h) (by intros; positivity)


open Set

namespace Grid

lemma tail_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1/t^2) (Ioi a) ∧
    (∫ t in Ioi a, 1/t^2) = 1/a := by
  have he (t : ℝ) : 1/t^2 = t ^ (-2 : ℝ) := by
    rw [show (-2:ℝ) = -↑(2:ℕ) by norm_num, Real.rpow_neg_natCast]; norm_num
  simp_rw [he]
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) ha, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num
  exact Real.rpow_neg_one _

def stair (k L : ℕ) (t : ℝ) : ℝ := ⌊((k:ℝ)/L)*t⌋ / t^2

lemma stair_integral {k L : ℕ} (hk : 1 ≤ k) (hL : k ≤ L) :
    IntegrableOn (stair k L) (Ioc 0 L) ∧
    (∫ t in Ioc (0 : ℝ) L, stair k L t) = (k*H k - k)/L := by
  have hp := hk.trans hL
  let a (j : ℕ) := (L:ℝ)*j/k
  let F (j : ℕ) := (Ici (a j)).indicator (fun t => 1/t^2)
  have he : EqOn (stair k L) (fun t => ∑ j ∈ Finset.Icc 1 k, F j t) (Ioc 0 L) := by
    intro t ht
    have h : (0:ℝ) < t := ht.1
    have hn : (0:ℝ) < k/L*t := by positivity
    have hl : ⌊(k:ℝ)/L*t⌋₊ ≤ k := Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ (k:ℝ)/L)).trans_eq
        (div_mul_cancel₀ _ (by positivity)))
    have eq : (Finset.Icc 1 k).filter (fun j => t ∈ Ici (a j)) =
        Finset.Icc 1 ⌊(k:ℝ)/L*t⌋₊ := by
      ext j
      have hh : t ∈ Ici (a j) ↔ j ≤ ⌊(k:ℝ)/L*t⌋₊ := by
        rw [mem_Ici, Nat.le_floor_iff hn.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        unfold a
        rw [div_le_iff₀ (by positivity), mul_comm t, mul_comm (L:ℝ)]
      simp only [Finset.mem_filter, Finset.mem_Icc, hh]
      omega
    rw [stair, ← Int.natCast_floor_eq_floor hn.le, Int.cast_natCast]
    have e := Finset.sum_filter (s := Finset.Icc 1 k) (fun j => t ∈ Ici (a j)) (fun _ => 1/t^2)
    rw [eq, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
      mul_one_div] at e
    rw [e]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : t ∈ Ici (a j) <;> simp [F, hj]
  have aux (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      IntegrableOn (F j) (Ioc 0 L) ∧ (∫ t in Ioc (0 : ℝ) L, F j t) = k*(1/(j:ℝ))/L - 1/L := by
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    have ha : 0 < a j := by unfold a; positivity
    have hb : a j ≤ L := by
      unfold a
      rw [div_le_iff₀ (by positivity)]
      gcongr
    have h1 : Ici (a j) ∩ Ioc 0 (L:ℝ) = Icc (a j) L := by
      ext t; simp; grind
    unfold F
    rw [integrableOn_indicator_iff measurableSet_Ici, h1, setIntegral_indicator measurableSet_Ici,
      inter_comm, h1, integral_Icc_eq_integral_Ioc, integrableOn_Icc_iff_integrableOn_Ioc]
    have hi := (tail_sq ha).1.mono_set (show Ioc (a j) L ⊆ Ioi (a j) from fun _ ht => ht.1)
    refine ⟨hi, ?_⟩
    have hu := setIntegral_union (show Disjoint (Ioc (a j) (L:ℝ)) (Ioi L) by
      exact disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h') measurableSet_Ioi hi
      (tail_sq (by positivity : 0 < (L:ℝ))).1
    rw [Ioc_union_Ioi_eq_Ioi hb, (tail_sq ha).2, (tail_sq (by positivity : 0 < (L:ℝ))).2] at hu
    rw [eq_sub_iff_add_eq.mpr hu.symm]
    unfold a
    field_simp
  rw [integrableOn_congr_fun he measurableSet_Ioc, setIntegral_congr_fun measurableSet_Ioc he,
    integral_finsetSum _ (fun j hj => (aux j hj).1)]
  refine ⟨integrable_finsetSum _ (fun j hj => (aux j hj).1), ?_⟩
  rw [Finset.sum_congr rfl (fun j hj => (aux j hj).2), Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp [H]
  ring

def jump (k L : ℕ) (t : ℝ) := stair (k+1) L t - stair k L t

lemma jump_integral {k L : ℕ} (hk : 1 ≤ k) (hL : k < L) :
    IntegrableOn (jump k L) (Ioc 0 L) ∧ (∫ t in Ioc (0:ℝ) L, jump k L t) = H k / L := by
  obtain ⟨h1,h2⟩ := stair_integral hk hL.le
  obtain ⟨h3,h4⟩ := stair_integral (k := k+1) (by omega) hL
  refine ⟨h3.sub h1, ?_⟩
  unfold jump
  rw [integral_sub h3 h1, h4, h2, H, Finset.sum_Icc_succ_top (by omega)]
  push_cast
  unfold H
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  field_simp
  ring

end Grid

theorem harmonic_threshold_identity {k : ℕ} (hk : 1 ≤ k) (ht : k < T) :
    (∫ t in Set.Ioc (0:ℝ) T, ((⌊((k:ℝ)+1)*t/T⌋ : ℝ) - ⌊(k:ℝ)*t/T⌋) / t^2) = H k / T := by
  simpa only [jump, stair, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, sub_div]
    using (jump_integral hk ht).2


namespace Grid
variable {L q : ℕ}

lemma width_integral (hT : 1 ≤ T) (hL : T ≤ L) :
    IntegrableOn (fun t => width T L t / t^2) (Ioc 0 L) ∧
    (∫ t in Ioc (0:ℝ) L, width T L t / t^2) ≤ H (L-1) * V T / L ∧
    ∀ t : ℝ, 0 < t → 0 ≤ width T L t / t^2 := by
  let w (k : ℕ) := (mass T L 1 k : ℝ) + (mass T L (-1) k : ℝ)
  have he (t : ℝ) : width T L t / t^2 = ∑ k ∈ Finset.Ico 1 L, w k * jump k L t := by
    simp only [width, rounded, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold w jump stair
    simp only [Nat.add_zero]
    ring
  have hw (k : ℕ) (hk : k ∈ Finset.Ico 1 L) : 0 ≤ w k := add_nonneg
    (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1) (mass_nonneg _ _ _ (Finset.mem_Ico.mp hk).1)
  have hi (k : ℕ) (hk : k ∈ Finset.Ico 1 L) : IntegrableOn (fun t => w k * jump k L t)
      (Ioc 0 L) := Integrable.const_mul
    (jump_integral (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).1 _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_, ?_⟩
  · rw [integral_finsetSum _ hi]
    have hs : ∑ k ∈ Finset.Ico 1 L, w k = V T := by
      unfold w V; rw [Finset.sum_add_distrib, mass_pos_sum hT hL, mass_neg_sum hT hL]
    rw [← hs, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
    rw [integral_const_mul, (jump_integral ha hb).2, ← mul_div_assoc, mul_comm (w k)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (H_mono (by omega))
      (hw k hk)) (by positivity)
  · intro t ht
    refine Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sub_nonneg.mpr ?_)
    unfold stair
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Int.floor_mono (show (k:ℝ)/L*t ≤ (↑(k+1):ℝ)/L*t by gcongr; omega)

lemma core_loss (hT : 4 ≤ T) (hq : 1 ≤ q) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ t : ℝ, T < t → (core hT hq).h t ≤ M) :
    loss (core hT hq).h ≤ H (q*T-1) * V T / (↑(q*T):ℝ) + M/T := by
  have hp : (0:ℝ) < T := by positivity
  have hl := Nat.le_mul_of_pos_left T hq
  obtain ⟨hw,hw',hn⟩ := width_integral (by omega : 1 ≤ T) hl
  let f (t : ℝ) := (core hT hq).h t / t^2
  change (∫ t in Ioi (0 : ℝ), f t) ≤ _
  by_cases hi : IntegrableOn f (Ioi 0)
  · have h1 := hi.mono_set (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ h => h.1)
    have h2 := hi.mono_set (Ioi_subset_Ioi hp.le)
    rw [← Ioc_union_Ioi_eq_Ioi hp.le, setIntegral_union (t := Ioi (T:ℝ)) (disjoint_left.mpr
      fun _ h h' => (not_lt.mpr h.2) h') measurableSet_Ioi h1 h2]
    apply add_le_add
    · have hsub : Ioo (0:ℝ) T ⊆ Ioc (0:ℝ) (↑(q*T)) :=
        fun _ h => ⟨h.1,h.2.le.trans (Nat.cast_le.mpr hl)⟩
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine (setIntegral_mono_on (h1.mono_set Ioo_subset_Ioc_self) (hw.mono_set hsub)
        measurableSet_Ioo (fun t ht => div_le_div_of_nonneg_right
          (core_near hT hq t ht).2 (sq_nonneg _))).trans (le_trans ?_ hw')
      refine setIntegral_mono_set hw ?_ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hn t ht.1
    · refine (setIntegral_mono_on h2 (Integrable.const_mul (tail_sq hp).1 M)
        measurableSet_Ioi (fun t ht => ?_)).trans_eq ?_
      · rw [mul_one_div]; exact div_le_div_of_nonneg_right (hu t ht) (sq_nonneg _)
      · rw [integral_const_mul, (tail_sq hp).2, mul_one_div]
  · rw [integral_undef hi]
    have := H_nonneg (q*T-1)
    have := V_nonneg T
    positivity


end Grid

theorem singlePeriod_eps_le (hT : 4 ≤ T) :
    (c_T T hT).eps ≤ (H (T-1) * V T + Q T) / T := by
  have h := core_loss hT (le_refl 1) (Q_nonneg T) (fun t ht => by
    rw [← singlePeriod_K_eq hT]
    exact ((c_T T hT).h_bounds t (lt_trans (by positivity) ht)).2)
  rw [one_mul, ← add_div] at h
  exact h


theorem singlePeriod_periodic (hT : 4 ≤ T) : Function.Periodic (c_T T hT).f (T:ℝ) := by
  refine (core hT (le_refl 1)).periodic_of_clears (singlePeriod_balanced hT) ?_
  simpa using core_clears hT (le_refl 1)

theorem singlePeriod_grid (hT : 4 ≤ T) (i : (c_T T hT).ι) :
    ∃ k ∈ Finset.Icc 1 T, (c_T T hT).a i = (k:ℚ)/T := by
  rcases i with _|⟨k|k⟩
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [c_T, core]⟩
  · have h := Finset.mem_Ico.mp k.property
    simp only [one_mul] at h
    exact ⟨k.val+1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [c_T, core]⟩
  · have h := Finset.mem_Ico.mp k.property
    simp only [one_mul] at h
    exact ⟨k.val, Finset.mem_Icc.mpr ⟨h.1,h.2.le⟩, by simp [c_T, core]⟩

theorem variation_zero_lower (hT : 4 ≤ T) (ρ : ℂ) (h : 0 < ρ.re) (h' : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    ρ.re * ‖transform g ρ‖ * ((T:ℝ)/(H (T-1)+1))^ρ.re ≤ V T := by
  have hv := V_nonneg T
  have ht : (0:ℝ) < T := by positivity
  have hh : 0 < H (T-1) + 1 := by have := H_nonneg (T-1); positivity
  have he : (c_T T hT).eps ≤ V T * ((H (T-1)+1)/T) := by
    refine (singlePeriod_eps_le hT).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold V; nlinarith [P_nonneg T]) ht.le
  have hs : ρ.re * ‖transform g ρ‖ ≤ (V T * ((H (T-1)+1)/T))^ρ.re * (V T)^(1-ρ.re) :=
    (theorem1_spectral_lower_bound (c_T T hT) ρ h h' hz).trans (mul_le_mul
      (Real.rpow_le_rpow (c_T T hT).eps_bounds.1 he h.le)
      (Real.rpow_le_rpow (c_T T hT).K_nonneg (singlePeriod_K_le hT) (sub_nonneg.mpr h'.le))
      (Real.rpow_nonneg (c_T T hT).K_nonneg _) (by positivity))
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ((T:ℝ)/(H (T-1)+1))^ρ.re)).trans_eq
  rw [Real.mul_rpow hv (by positivity), mul_right_comm (V T ^ ρ.re), mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ ht.ne',
    div_self hh.ne', Real.one_rpow, mul_one, ← Real.rpow_add_of_nonneg hv h.le
      (sub_nonneg.mpr h'.le), add_sub_cancel, Real.rpow_one]

end SpectralCost
