import SpectralCost.SinglePeriod

noncomputable section
namespace SpectralCost
open Grid

namespace Carry

def hit (x : ℝ) (j : ℕ) : ℕ := if 1/2 ≤ Int.fract ((j:ℝ)*x) then 1 else 0

lemma shift (x : ℝ) (n i : ℕ) :
    Int.fract ((↑(n+i):ℝ)*x) = Int.fract (Int.fract ((n:ℝ)*x) + i*x) := by
  rw [Nat.cast_add, add_mul, ← Int.fract_sub_intCast _ ⌊(n:ℝ)*x⌋]
  congr 1
  unfold Int.fract
  ring

lemma hit_run (f : ℕ → ℕ) {r d N : ℕ} (h : r+d ≤ N)
    (he : ∀ i < d, f (r+i) = 1) : d ≤ ∑ j ∈ Finset.range N, f j := by
  apply le_trans _ (Finset.sum_le_sum_of_subset
    (Finset.range_mono (show r+d ≤ N from h)) (f := f))
  rw [Finset.sum_range_add]
  have e : ∑ i ∈ Finset.range d, f (r+i) = d := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => he i (Finset.mem_range.mp hi))]
    simp
  omega

lemma block {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : (d:ℝ)*x ≤ 1/2)
    (hd' : 1/2 ≤ ((d:ℝ)+1)*x) (y : ℝ) (hy : 0 ≤ y) (hy' : y < 1) :
    d ≤ ∑ i ∈ Finset.range (2*d+1), (if 1/2 ≤ Int.fract (y+i*x) then (1:ℕ) else 0) := by
  by_cases h : y < 1/2
  · let r := ⌈(1/2-y)/x⌉₊
    have hr : r ≤ d+1 := Nat.ceil_le.mpr (by push_cast; rw [div_le_iff₀ hx]; linarith)
    have hl := (div_le_iff₀ hx).mp (Nat.le_ceil ((1/2-y)/x))
    have hu := (lt_div_iff₀ hx).mp (show (r:ℝ)-1 < (1/2-y)/x by
      have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr h.le) hx.le)
      unfold r; linarith)
    change 1/2-y ≤ (r:ℝ)*x at hl
    refine hit_run _ (r := r) (by omega) ?_
    intro i hi
    have hix := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ d by exact_mod_cast hi) hx.le
    have hi0 : 0 ≤ (i:ℝ)*x := by positivity
    rw [Nat.cast_add]
    change (if 1/2 ≤ Int.fract (y + ((r:ℝ)+i)*x) then 1 else 0) = _
    rw [Int.fract_eq_self.mpr ⟨by positivity, by nlinarith⟩, if_pos (by nlinarith)]
  · have pair (i : ℕ) (hi : i < d) :
        1 ≤ (if 1/2 ≤ Int.fract (y+i*x) then (1:ℕ) else 0) +
          (if 1/2 ≤ Int.fract (y+↑(d+1+i)*x) then (1:ℕ) else 0) := by
      have hi' : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
      have hx' := mul_le_mul_of_nonneg_right hi' hx.le
      have hi0 : 0 ≤ (i:ℝ)*x := by positivity
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      change 1 ≤ (if 1/2 ≤ Int.fract (y+i*x) then 1 else 0) +
        (if 1/2 ≤ Int.fract (y+((d:ℝ)+1+i)*x) then 1 else 0)
      by_cases hw : y+i*x < 1
      · rw [Int.fract_eq_self.mpr ⟨by positivity, hw⟩, if_pos (by linarith)]
        omega
      · rw [← Int.fract_sub_one (y+((d:ℝ)+1+i)*x),
          (Int.fract_eq_self (a := y+((d:ℝ)+1+i)*x-1)).mpr ⟨by nlinarith, by nlinarith⟩,
          if_pos (show 1/2 ≤ y+((d:ℝ)+1+i)*x-1 by nlinarith)]
        omega
    rw [show 2*d+1 = d+1+d by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hp := Finset.sum_le_sum (s := Finset.range d) (fun i hi => pair i (Finset.mem_range.mp hi))
    rw [Finset.sum_add_distrib] at hp
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hp
    omega

lemma blocks {x : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (init : d ≤ ∑ i ∈ Finset.range (2*d), hit x (1+i))
    (step : ∀ n : ℕ, d ≤ ∑ i ∈ Finset.range (2*d+1), hit x (n+i))
    (q : ℕ) (hq : 2*d ≤ q) :
    q ≤ (∑ i ∈ Finset.range q, hit x (1+i))*4 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q ≤ 4*d
    · have h' := init.trans (Finset.sum_le_sum_of_subset (Finset.range_mono hq))
      omega
    · let m := q-(2*d+1)
      have hm : 2*d ≤ m := by unfold m; omega
      have h' := ih m (by unfold m; omega) hm
      have hs := step (1+m)
      conv_rhs => rw [show q = m+(2*d+1) by unfold m; omega, Finset.sum_range_add]
      simp only [← Nat.add_assoc] at *
      omega

end Carry

open Carry

theorem carry_cover_quarter (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : (1:ℝ)/q ≤ x) (hx' : x < 1) :
    ((Finset.Icc 1 q).filter (fun j : ℕ => (1/2:ℝ) ≤ Int.fract (j*x))).card * 4 ≥ q := by
  have hp : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have e : (∑ i ∈ Finset.range q, hit x (1+i)) =
      ((Finset.Icc 1 q).filter (fun j : ℕ => (1/2:ℝ) ≤ Int.fract (j*x))).card := by
    have hs : Finset.Icc 1 q = Finset.Ico 1 (q+1) := by ext; simp
    have he := Finset.sum_boole (R := ℕ) (fun j : ℕ => 1/2 ≤ Int.fract (j*x)) (Finset.Icc 1 q)
    rw [Nat.cast_id] at he
    rw [← he, hs, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    rfl
  rw [← e]
  by_cases ha : 1/2 ≤ x
  · let z := 1-x
    have hz : 0 < z := sub_pos.mpr hx'
    let d := ⌊(1/2)/z⌋₊
    have hd : 1 ≤ d := (Nat.le_floor_iff (by positivity)).mpr (by
      push_cast; rw [le_div_iff₀ hz]; unfold z; linarith)
    have h1 := (le_div_iff₀ hz).mp (Nat.floor_le (by positivity : 0 ≤ (1/2)/z))
    have h2 := (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one ((1/2)/z))
    have init (i : ℕ) (hi : i < d) : hit x (1+i) = 1 := by
      have h : (1:ℝ)+i ≤ d := by exact_mod_cast (show 1+i ≤ d by omega)
      have e := (mul_le_mul_of_nonneg_right h hz.le).trans h1
      rw [hit, Nat.cast_add, Nat.cast_one, ← Int.fract_sub_intCast _ (i:ℤ), Int.cast_natCast]
      unfold z at e
      rw [Int.fract_eq_self.mpr ⟨by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) i]⟩,
        if_pos (by nlinarith)]
    by_cases h : 2*d ≤ q
    · refine blocks hd (hit_run _ (r := 0) (by omega) (by simpa using init)) ?_ q h
      intro n
      rw [← Finset.sum_range_reflect]
      refine (block hz h1 h2.le (Int.fract ((↑(n+2*d):ℝ)*x)) (Int.fract_nonneg _)
        (Int.fract_lt_one _)).trans_eq (Finset.sum_congr rfl ?_)
      intro i hi
      have hi' : i ≤ 2*d := by have := Finset.mem_range.mp hi; omega
      simp only [hit, Nat.add_sub_cancel]
      have he : Int.fract ((↑(n+(2*d-i)):ℝ)*x) =
          Int.fract (Int.fract ((↑(n+2*d):ℝ)*x) + i*z) := by
        rw [← Int.fract_add_intCast _ (i:ℤ), Int.cast_natCast,
          ← Int.fract_sub_intCast _ ⌊(↑(n+2*d):ℝ)*x⌋]
        congr 1
        rw [Nat.cast_add, Nat.cast_sub hi', Nat.cast_add]
        unfold z Int.fract
        ring
      rw [he]
    · have h' := hit_run (fun i => hit x (1+i)) (N := q) (r := 0) (d := min d q)
        (by omega) (fun i hi => by rw [zero_add]; exact init i (by omega))
      omega
  · have hh : 1 < (1/2)/x := (lt_div_iff₀ hp).mpr (by linarith)
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero
      (show ⌈(1/2)/x⌉₊ ≠ 0 from (Nat.ceil_pos.mpr (by linarith)).ne')
    have hd0 : 1 ≤ d := by
      have := Nat.lt_ceil.mpr (show (↑(1:ℕ):ℝ) < (1/2)/x by simpa using hh)
      omega
    have h1 := (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp (show d < ⌈(1/2)/x⌉₊ by omega))
    have h2 := Nat.le_ceil ((1/2)/x)
    rw [hd, Nat.cast_succ, div_le_iff₀ hp] at h2
    have h3 : 2*d ≤ q := by
      have he := (div_le_iff₀ (by positivity : 0 < (q:ℝ))).mp hx
      exact_mod_cast (le_of_mul_le_mul_right (show 2*(d:ℝ)*x ≤ q*x by nlinarith) hp)
    refine blocks hd0 ?_ ?_ q h3
    swap
    ·
      intro n
      simp only [hit, shift x n]
      exact block hp h1.le h2 _ (Int.fract_nonneg _) (Int.fract_lt_one _)
    refine hit_run _ (r := d) (by omega) ?_
    intro i hi
    have hi' : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
    have he := mul_le_mul_of_nonneg_right hi' hp.le
    have hi0 : 0 ≤ (i:ℝ)*x := by positivity
    rw [hit, Nat.cast_add, Nat.cast_one, Nat.cast_add,
      Int.fract_eq_self.mpr ⟨by positivity, by nlinarith⟩, if_pos (by nlinarith)]


namespace Carry
variable {T : ℕ}

def weight (T : ℕ) : ℚ := 4 * (varQ T 1 T + varQ T (-1) T) / (2*T)

lemma weight_eq (T : ℕ) : (weight T : ℝ) = 4*V T / (2*T) := by
  simp [weight, cast_varQ, variation_top _ le_rfl, V, P, Q]

lemma weight_nn (T : ℕ) : 0 ≤ (weight T : ℝ) := by
  rw [weight_eq]; have := V_nonneg T; positivity

abbrev q (T : ℕ) := 2*T
abbrev L (T : ℕ) := q T*T
lemma qpos (hT : 4 ≤ T) : 1 ≤ q T := by unfold q; omega
abbrev J (T : ℕ) := ↥(Finset.Icc 1 T)

def repair (hT : 4 ≤ T) : Floors where
  ι := J T ⊕ J T ⊕ J T
  a := fun i => match i with
    | .inl j => (2*(j.val:ℚ)-1)/(L T)
    | .inr (.inl j) => (2*(j.val:ℚ))/(L T)
    | .inr (.inr j) => (2*((T:ℚ)+j.val))/(L T)
  c := fun i => match i with
    | .inl _ => -2*weight T
    | .inr (.inl _) => -weight T
    | .inr (.inr _) => weight T
  pos := by
    have hp : (0:ℚ) < L T := by unfold L q; positivity
    rintro (j|j|j) <;> dsimp
    · have h : (1:ℚ) ≤ j.val := by exact_mod_cast (Finset.mem_Icc.mp j.property).1
      exact div_pos (by linarith) hp
    · have := (Finset.mem_Icc.mp j.property).1; positivity
    · positivity
  small := by
    have hp : (0:ℚ) < L T := by unfold L q; positivity
    have hb : (4:ℚ)*T ≤ L T := by
      unfold L q; push_cast
      have ht : (4:ℚ) ≤ T := by exact_mod_cast hT
      nlinarith
    rintro (j|j|j) <;> dsimp <;> rw [div_le_one hp] <;>
      have hj : (j.val:ℚ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp j.property).2
    all_goals linarith [Nat.cast_nonneg (α := ℚ) T]

lemma repair_sum (hT : 4 ≤ T) (F : ℝ → ℝ → ℝ) :
    let d := repair hT
    ∑ i, F (d.a i) (d.c i) =
      (∑ j ∈ Finset.Icc 1 T, F ((2*(j:ℝ)-1)/(L T)) (-2*weight T)) +
      ((∑ j ∈ Finset.Icc 1 T, F ((2*(j:ℝ))/(L T)) (-weight T)) +
       ∑ j ∈ Finset.Icc 1 T, F ((2*((T:ℝ)+j))/(L T)) (weight T)) := by
  dsimp only [repair]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_neg,
    Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one]
  congr 1
  · symm; apply Finset.sum_subtype; intro; rfl
  · congr 1 <;> symm <;> apply Finset.sum_subtype <;> intro <;> rfl

lemma by_parity (T : ℕ) (f : ℝ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (2*T), f j) =
    (∑ j ∈ Finset.Icc 1 T, f (2*(j:ℝ)-1)) + ∑ j ∈ Finset.Icc 1 T, f (2*(j:ℝ)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2*(T+1) = 2*T+1+1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring_nf

lemma by_half (T : ℕ) (f : ℝ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (2*T), f j) =
    (∑ j ∈ Finset.Icc 1 T, f j) + ∑ j ∈ Finset.Icc 1 T, f ((T:ℝ)+j) := by
  have he (m : ℕ) (g : ℝ → ℝ) : ∑ j ∈ Finset.Icc 1 m, g j =
      ∑ i ∈ Finset.range m, g (↑(1+i)) := by
    rw [show Finset.Icc 1 m = Finset.Ico 1 (m+1) by ext; simp, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
  rw [he, he, he T (fun i => f ((T:ℝ)+i)), two_mul, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring_nf

/-- Odd, even, and doubled upper-half terms, after collecting equal frequencies. -/
lemma repair_eval (hT : 4 ≤ T) (f : ℝ → ℝ) :
    let d := repair hT
    ∑ i, (d.c i:ℝ) * f (d.a i) =
      (weight T : ℝ) * ∑ j ∈ Finset.Icc 1 (q T),
        (f (2*(j:ℝ)/L T) - 2*f ((j:ℝ)/L T)) := by
  dsimp only
  rw [repair_sum hT (fun a c => c*f a), Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (2:ℝ), by_half T (fun j => f (2*j/L T)), by_parity T (fun j => f (j/L T))]
  simp only [← Finset.mul_sum]
  ring

lemma repair_balanced (hT : 4 ≤ T) : (repair hT).Balanced := by
  rw [Floors.Balanced, repair_eval hT (fun a => a)]
  simp [mul_div_assoc]

lemma repair_clears (hT : 4 ≤ T) : (repair hT).Clears (L T) := by
  have hp : (0:ℝ) < L T := by unfold L q; positivity
  rintro (j|j|j)
  · refine ⟨2*(j.val:ℤ)-1, ?_⟩; simp [repair]; field_simp
  · refine ⟨2*(j.val:ℤ), ?_⟩; simp [repair]; field_simp
  · refine ⟨2*((T:ℤ)+j.val), ?_⟩; simp [repair]; field_simp

lemma repair_K (hT : 4 ≤ T) : (repair hT).K = 4*V T := by
  rw [Floors.K, repair_sum hT (fun _ c => c)]
  simp [Nat.card_Icc, weight_eq]
  field_simp

lemma repair_B (hT : 4 ≤ T) : (repair hT).B = 8*V T := by
  rw [Floors.B, repair_sum hT (fun _ c => |c|)]
  simp [Nat.card_Icc, abs_mul, abs_of_nonneg (weight_nn T)]
  rw [weight_eq]
  field_simp
  ring

lemma carry_digit (y : ℝ) :
    (⌊2*y⌋:ℝ) - 2*⌊y⌋ = if 1/2 ≤ Int.fract y then 1 else 0 := by
  have e : 2*y = 2*Int.fract y + (↑(2*⌊y⌋):ℝ) := by unfold Int.fract; push_cast; ring
  rw [e, Int.floor_add_intCast]
  push_cast
  split
  · rename_i h
    rw [Int.floor_eq_iff.mpr (show (↑(1:ℤ):ℝ) ≤ 2*Int.fract y ∧
        2*Int.fract y < (↑(1:ℤ):ℝ)+1 by push_cast; constructor <;> linarith [Int.fract_lt_one y])]
    push_cast
    ring
  · rename_i h
    rw [Int.floor_eq_zero_iff.mpr ⟨by linarith [Int.fract_nonneg y], by linarith⟩]
    push_cast
    ring

def R (T : ℕ) (t : ℝ) := (4*V T / q T) * ∑ j ∈ Finset.Icc 1 (q T),
  ((⌊2*(j:ℝ)*t/L T⌋ : ℝ) - 2*⌊(j:ℝ)*t/L T⌋)

lemma repair_f (hT : 4 ≤ T) (t : ℝ) : (repair hT).f t = R T t := by
  rw [Floors.f, repair_eval hT (fun a => (⌊a*t⌋:ℝ)), weight_eq]
  simp [R, q, div_mul_eq_mul_div]

lemma repair_count (hT : 4 ≤ T) (t : ℝ) :
    (repair hT).f t = (weight T : ℝ) *
      ((Finset.Icc 1 (q T)).filter (fun j : ℕ => 1/2 ≤ Int.fract (j*(t/L T)))).card := by
  rw [Floors.f, repair_eval hT (fun a => (⌊a*t⌋:ℝ)), ← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2*(j:ℝ)/L T*t = 2*(j*(t/L T)) by ring,
    show (j:ℝ)/L T*t = j*(t/L T) by ring, carry_digit]

lemma repair_far (hT : 4 ≤ T) (t : ℝ) (ht : T ≤ t) (ht' : t < L T) :
    V T ≤ (repair hT).f t := by
  have hq : 2 ≤ q T := by unfold q; omega
  have hl : (0:ℝ) < L T := by unfold L q; positivity
  have hx : (1:ℝ)/q T ≤ t/L T := by
    rw [div_le_div_iff₀ (by positivity) hl]
    simp only [L, Nat.cast_mul, one_mul]
    rw [mul_comm t]; gcongr
  rw [repair_count]
  have e := carry_cover_quarter _ hq _ hx ((div_lt_one hl).mpr ht')
  have e' : (q T:ℝ) ≤ (((Finset.Icc 1 (q T)).filter
      (fun j : ℕ => 1/2 ≤ Int.fract (j*(t/L T)))).card:ℝ)*4 := by exact_mod_cast e
  have hh := mul_le_mul_of_nonneg_left e' (weight_nn T)
  have he : (weight T:ℝ) * q T = 4*V T := by rw [weight_eq]; unfold q; push_cast; field_simp
  linarith

end Carry


namespace Carry

lemma sum_indices (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (j:ℝ)) = N*((N:ℝ)+1)/2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma repair_entropy {T : ℕ} (hT : 4 ≤ T) :
    (repair hT).entropy = 4*(1+1/(q T:ℝ))*Real.log 2 * V T/T := by
  unfold Floors.entropy
  simp only [mul_assoc]
  rw [repair_eval hT (fun a => a * Real.log a)]
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 (q T)) :
      2*(j:ℝ)/L T * Real.log (2*(j:ℝ)/L T) - 2 * ((j:ℝ)/L T * Real.log ((j:ℝ)/L T)) =
      (2*Real.log 2 / L T) * j := by
    have := (Finset.mem_Icc.mp hj).1
    have hp : (0:ℝ) < L T := by unfold L q; positivity
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, sum_indices, weight_eq]
  unfold L q
  push_cast
  field_simp

lemma harmonic_sq (n : ℕ) : H n ^ 2 ≤ 2*n := by
  have hs (m : ℕ) : (∑ j ∈ Finset.Icc 1 m, ((1:ℝ)/j)^2) ≤ 2-1/(m:ℝ) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases h : m = 0
      · subst m; norm_num
      push_cast
      have hp : (0:ℝ) < m := by positivity
      have e : (1 / ((m:ℝ)+1))^2 ≤ 1/(m:ℝ) - 1/(m+1) := by
        field_simp
        nlinarith
      linarith
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n) (fun j => (1:ℝ)/j) (fun _ => 1)
  simp only [one_pow, mul_one, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((hs n).trans (sub_le_self _ (by positivity)))
    (Nat.cast_nonneg _))

lemma harmonic_grid (T : ℕ) : H (L T-1) ≤ q T := by
  apply (H_mono (Nat.sub_le (L T) 1)).trans
  have h := harmonic_sq (L T)
  unfold L q at *
  push_cast at *
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

def join (a b : Floors) : Floors where
  ι := a.ι ⊕ b.ι
  a := Sum.elim a.a b.a
  c := Sum.elim a.c b.c
  pos := by rintro (i|i); exact a.pos i; exact b.pos i
  small := by rintro (i|i); exact a.small i; exact b.small i

lemma join_sum (a b : Floors) (F : ℝ → ℝ → ℝ) :
    ∑ i, F ((join a b).a i) ((join a b).c i) =
    (∑ i, F (a.a i) (a.c i)) + ∑ i, F (b.a i) (b.c i) := by
  exact Fintype.sum_sum_type (fun i : a.ι ⊕ b.ι =>
    F (Sum.elim a.a b.a i : ℚ) (Sum.elim a.c b.c i : ℚ))

variable {T : ℕ}
abbrev data (hT : 4 ≤ T) := join (core hT (qpos hT)) (repair hT)

lemma data_f (hT : 4 ≤ T) (t : ℝ) :
    (data hT).f t = (core hT (qpos hT)).f t + (repair hT).f t :=
  join_sum _ _ (fun a c => c*⌊a*t⌋)

lemma data_clears (hT : 4 ≤ T) : (data hT).Clears (L T) := by
  rintro (i|i)
  · exact core_clears hT (qpos hT) i
  · exact repair_clears hT i

lemma data_entropy (hT : 4 ≤ T) :
    (data hT).entropy = (core hT (qpos hT)).entropy + (repair hT).entropy :=
  join_sum _ _ (fun a c => c*a*Real.log a)

end Carry

variable {T : ℕ}

theorem carry_balanced (hT : 4 ≤ T) : (data hT).Balanced := by
  have h := join_sum (core hT (qpos hT)) (repair hT) (fun a c => c*a)
  have hc := core_balanced hT (qpos hT)
  have hr := repair_balanced hT
  unfold Floors.Balanced at *
  exact h.trans (by rw [hc, hr, add_zero])

theorem carry_majorizes (hT : 4 ≤ T) (t : ℝ) (ht : 0 < t) : g t ≤ (data hT).f t := by
  have hl : 4 ≤ L T := hT.trans (Nat.le_mul_of_pos_left _ (qpos hT))
  refine (data hT).periodicity_reduction (carry_balanced hT) (data_clears hT)
    (by exact_mod_cast hl) ?_ t ht
  intro u hu
  rw [data_f]
  rcases lt_or_ge u T with he|he
  · rw [repair_count]
    exact (core_near hT (qpos hT) u ⟨hu.1,he⟩).1.trans
      (le_add_of_nonneg_right (mul_nonneg (weight_nn _) (Nat.cast_nonneg _)))
  · rw [g_eq_zero_of_ge_four _ (le_trans (by exact_mod_cast hT) he)]
    linarith [(core_bounds hT (qpos hT) u).1, repair_far hT u he hu.2]

def c_T_carry (T : ℕ) (hT : 4 ≤ T) : Cert :=
  ⟨data hT, carry_balanced hT, carry_majorizes hT⟩

theorem carry_B_le (hT : 4 ≤ T) : (c_T_carry T hT).B ≤ 10*V T := by
  have h : (c_T_carry T hT).B = (core hT (qpos hT)).B + (repair hT).B :=
    join_sum _ _ (fun _ c => |c|)
  rw [h, repair_B]
  linarith [core_B hT (qpos hT)]

theorem carry_K_le (hT : 4 ≤ T) : (c_T_carry T hT).K ≤ 5*V T := by
  have h : (c_T_carry T hT).K = (core hT (qpos hT)).K + (repair hT).K := by
    unfold Floors.K
    rw [← neg_add]; exact congrArg Neg.neg (join_sum _ _ (fun _ c => c))
  rw [h, repair_K, core_K]
  have := (delta_bounds hT (qpos hT)).2
  unfold V
  linarith [P_nonneg T]

theorem carry_eps_precise (hT : 4 ≤ T) :
    (c_T_carry T hT).eps ≤ V T/T * (1 + H (L T-1)/(q T) +
      4*(1+1/(q T:ℝ))*Real.log 2) := by
  have hc := core_loss hT (qpos hT) (V_nonneg T) (fun t _ =>
    (sub_le_self _ (g_nonneg t)).trans (core_bounds hT (qpos hT) t).2)
  rw [Floors.loss_closed _ (core_balanced _ _)] at hc
  rw [Cert.eps_closed_form]
  change (data hT).entropy - Real.log 2 ≤ _
  rw [data_entropy, repair_entropy]
  unfold L
  rw [Nat.cast_mul, ← div_div] at hc
  linear_combination hc

theorem carry_eps_le (hT : 4 ≤ T) :
    (c_T_carry T hT).eps ≤ (2 + 9/2*Real.log 2)*V T / T := by
  have hp : (8:ℝ) ≤ q T := by exact_mod_cast (show 8 ≤ q T by unfold q; omega)
  have hq : (0:ℝ) < q T := by linarith
  have h1 := (div_le_one hq).mpr (harmonic_grid T)
  have h2 : (1:ℝ)/q T ≤ 1/8 := by gcongr
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine (carry_eps_precise hT).trans ?_
  rw [mul_div_assoc, mul_comm (V T / _)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg (V_nonneg _) (by positivity))


theorem carry_periodic (hT : 4 ≤ T) : Function.Periodic (c_T_carry T hT).f (L T:ℝ) :=
  (data hT).periodic_of_clears (carry_balanced hT) (data_clears hT)

theorem carry_formula (hT : 4 ≤ T) (t : ℝ) :
    (c_T_carry T hT).f t = raw T (L T) t - delta T (q T) * ⌊t/T⌋ + R T t := by
  change (data hT).f t = _
  rw [data_f, core_f, repair_f]

end SpectralCost
