import Mathlib
import Static
noncomputable section
namespace LeanStaticComposition
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
@[ext] structure O0 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O1 where
  c0 : ℝ
  c1 : ℝ
@[ext] structure O2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
@[ext] structure O3 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
@[ext] structure O4 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
@[ext] structure O5 where
  c0 : ℝ
@[ext] structure O6 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
@[ext] structure O7 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
@[ext] structure O8 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
def ValidParameters (p : O0) : Prop := (p.c0 ≥ (4 : ℝ)) ∧ (p.c1 ≥ (1 : ℝ)) ∧ (p.c2 ≥ (1 : ℝ)) ∧ (p.c3 ≥ (1 : ℝ)) ∧ (p.c4 > (0 : ℝ))
def ValidO1 (p : O0) (x : O1) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ))
def ValidO2 (p : O0) (x : O2) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 = (x.c0 + x.c1)) ∧ (x.c2 > (0 : ℝ))
def ValidO3 (p : O0) (x : O3) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 = (x.c0 + x.c1)) ∧ (x.c3 = x.c0)
def ValidO4 (p : O0) (x : O4) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > x.c0) ∧ (x.c2 = x.c0) ∧ (x.c2 ≤ x.c1) ∧ (x.c3 ≥ x.c2) ∧ (x.c3 ≤ ((2 : ℝ) * x.c1)) ∧ (x.c4 = (0 : ℝ))
def ValidO5 (p : O0) (x : O5) : Prop := (x.c0 > (0 : ℝ))
def ValidO6 (p : O0) (x : O6) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 ≥ x.c1) ∧ (x.c3 > (0 : ℝ))
def ValidO7 (p : O0) (x : O7) : Prop := (x.c0 > (0 : ℝ)) ∧ (x.c1 > (0 : ℝ)) ∧ (x.c2 ≥ x.c1) ∧ (x.c3 > (0 : ℝ))
def ValidO8 (p : O0) (x : O8) : Prop := (x.c4 > (0 : ℝ)) ∧ (x.c2 > (0 : ℝ)) ∧ (x.c3 ≥ x.c2) ∧ (x.c0 > (0 : ℝ)) ∧ (x.c1 ≥ x.c0)
def map_0 (p : O0) (x : O1) : O2 := ⟨x.c0, x.c1, (x.c0 + x.c1)⟩
def map_1 (p : O0) (x : O2) : O3 := ⟨x.c0, x.c1, x.c2, x.c0⟩
def map_2 (p : O0) (x : O3) : O4 := ⟨x.c1, x.c2, x.c1, (x.c2 + x.c3), (x.c3 - x.c0)⟩
def map_3 (p : O0) (x : O4) : O5 := ⟨x.c1⟩
def map_4 (p : O0) (x : O5) : O6 := ⟨x.c0, ((5 : ℝ) * x.c0), ((10 : ℝ) * x.c0), ((x.c0 / p.c0) * (((1 : ℝ) + (p.c3 / ((2 : ℝ) * p.c0))) + (((4 : ℝ) * ((1 : ℝ) + ((1 : ℝ) / ((2 : ℝ) * p.c0)))) * p.c4)))⟩
def map_5 (p : O0) (x : O6) : O7 := ⟨x.c0, x.c1, x.c2, x.c3⟩
def map_6 (p : O0) (x : O7) : O8 := ⟨(x.c3 + (x.c1 / p.c2)), (x.c3 + (x.c2 / p.c2)), x.c1, x.c2, x.c3⟩
def Candidate (p : O0) (x : O1) : O8 := (map_6 p (map_5 p (map_4 p (map_3 p (map_2 p (map_1 p (map_0 p x)))))))
def FrozenReference (p : O0) (x : O1) : O8 := ⟨((((x.c0 + x.c1) / p.c0) * (((1 : ℝ) + (p.c3 / ((2 : ℝ) * p.c0))) + (((4 : ℝ) * ((1 : ℝ) + ((1 : ℝ) / ((2 : ℝ) * p.c0)))) * p.c4))) + (((5 : ℝ) * (x.c0 + x.c1)) / p.c2)), ((((x.c0 + x.c1) / p.c0) * (((1 : ℝ) + (p.c3 / ((2 : ℝ) * p.c0))) + (((4 : ℝ) * ((1 : ℝ) + ((1 : ℝ) / ((2 : ℝ) * p.c0)))) * p.c4))) + (((10 : ℝ) * (x.c0 + x.c1)) / p.c2)), ((5 : ℝ) * (x.c0 + x.c1)), ((10 : ℝ) * (x.c0 + x.c1)), (((x.c0 + x.c1) / p.c0) * (((1 : ℝ) + (p.c3 / ((2 : ℝ) * p.c0))) + (((4 : ℝ) * ((1 : ℝ) + ((1 : ℝ) / ((2 : ℝ) * p.c0)))) * p.c4)))⟩
theorem defined_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ValidO2 p (map_0 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_1 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : ValidO3 p (map_1 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_2 (p : O0) (x : O3) (hp : ValidParameters p) (hx : ValidO3 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_2 (p : O0) (x : O3) (hp : ValidParameters p) (hx : ValidO3 p x) : ValidO4 p (map_2 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_3 (p : O0) (x : O4) (hp : ValidParameters p) (hx : ValidO4 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_3 (p : O0) (x : O4) (hp : ValidParameters p) (hx : ValidO4 p x) : ValidO5 p (map_3 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_4 (p : O0) (x : O5) (hp : ValidParameters p) (hx : ValidO5 p x) : (p.c0 ≠ (0 : ℝ)) ∧ (((2 : ℝ) * p.c0) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_4 (p : O0) (x : O5) (hp : ValidParameters p) (hx : ValidO5 p x) : ValidO6 p (map_4 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_5 (p : O0) (x : O6) (hp : ValidParameters p) (hx : ValidO6 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_5 (p : O0) (x : O6) (hp : ValidParameters p) (hx : ValidO6 p x) : ValidO7 p (map_5 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_map_6 (p : O0) (x : O7) (hp : ValidParameters p) (hx : ValidO7 p x) : (p.c2 ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_6 (p : O0) (x : O7) (hp : ValidParameters p) (hx : ValidO7 p x) : ValidO8 p (map_6 p x) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : (p.c2 ≠ (0 : ℝ)) ∧ (p.c0 ≠ (0 : ℝ)) ∧ (((2 : ℝ) * p.c0) ≠ (0 : ℝ)) := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1⟩
    try simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem nonempty_O1 : ∃ p : O0, ∃ x : O1, ValidParameters p ∧ ValidO1 p x := by
  set_option maxHeartbeats 100000 in
    refine ⟨⟨((4 : ℝ) + (1 : ℝ)), ((1 : ℝ) + (1 : ℝ)), ((1 : ℝ) + (1 : ℝ)), ((1 : ℝ) + (1 : ℝ)), ((0 : ℝ) + (1 : ℝ))⟩, ⟨((0 : ℝ) + (1 : ℝ)), ((0 : ℝ) + (1 : ℝ))⟩, ?_⟩
    norm_num [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6]
theorem nonempty_O2 : ∃ p : O0, ∃ x : O2, ValidParameters p ∧ ValidO2 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O1
    exact ⟨p, map_0 p x, hp, preserves_map_0 p x hp hx⟩
theorem nonempty_O3 : ∃ p : O0, ∃ x : O3, ValidParameters p ∧ ValidO3 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O2
    exact ⟨p, map_1 p x, hp, preserves_map_1 p x hp hx⟩
theorem nonempty_O4 : ∃ p : O0, ∃ x : O4, ValidParameters p ∧ ValidO4 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O3
    exact ⟨p, map_2 p x, hp, preserves_map_2 p x hp hx⟩
theorem nonempty_O5 : ∃ p : O0, ∃ x : O5, ValidParameters p ∧ ValidO5 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O4
    exact ⟨p, map_3 p x, hp, preserves_map_3 p x hp hx⟩
theorem nonempty_O6 : ∃ p : O0, ∃ x : O6, ValidParameters p ∧ ValidO6 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O5
    exact ⟨p, map_4 p x, hp, preserves_map_4 p x hp hx⟩
theorem nonempty_O7 : ∃ p : O0, ∃ x : O7, ValidParameters p ∧ ValidO7 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O6
    exact ⟨p, map_5 p x, hp, preserves_map_5 p x hp hx⟩
theorem nonempty_O8 : ∃ p : O0, ∃ x : O8, ValidParameters p ∧ ValidO8 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O7
    exact ⟨p, map_6 p x, hp, preserves_map_6 p x hp hx⟩
theorem units_0 : ((0 : Fin 6 → ℚ)) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_1 : ((0 : Fin 6 → ℚ)) = (((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_2 : (((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_3 : ((0 : Fin 6 → ℚ)) = (((0 : Fin 6 → ℚ) - ((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_4 : ((0 : Fin 6 → ℚ)) = ((((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_5 : ((((0 : Fin 6 → ℚ) - (0 : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_6 : ((0 : Fin 6 → ℚ)) = (((0 : Fin 6 → ℚ) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_7 : ((((0 : Fin 6 → ℚ) - (0 : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) + (0 : Fin 6 → ℚ)) - (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem candidate_equals_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : Candidate p x = FrozenReference p x := by
  set_option maxHeartbeats 100000 in
    have hg := defined_reference p x hp hx
    simp only [ValidParameters, ValidO1, ValidO2, ValidO3, ValidO4, ValidO5, ValidO6, ValidO7, ValidO8, map_0, map_1, map_2, map_3, map_4, map_5, map_6] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4⟩
    rcases hx with ⟨hx0, hx1⟩
    rcases hg with ⟨hg0, hg1, hg2⟩
    apply O8.ext <;> dsimp [Candidate, FrozenReference, map_0, map_1, map_2, map_3, map_4, map_5, map_6] <;> first | rfl | (field_simp <;> ring) | (ring_nf <;> ring)
end LeanStaticComposition

namespace LeanStaticComposition
open CategoryTheory
set_option maxHeartbeats 4000000
abbrev Parameters := {p : O0 // ValidParameters p}
theorem identity_O1 (p : O0) (x : O1) (hx : ValidO1 p x) : ValidO1 p (id x) := hx
def family_O1 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O1 // ValidO1 p.val x})
theorem identity_O2 (p : O0) (x : O2) (hx : ValidO2 p x) : ValidO2 p (id x) := hx
def family_O2 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O2 // ValidO2 p.val x})
theorem identity_O3 (p : O0) (x : O3) (hx : ValidO3 p x) : ValidO3 p (id x) := hx
def family_O3 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O3 // ValidO3 p.val x})
theorem identity_O4 (p : O0) (x : O4) (hx : ValidO4 p x) : ValidO4 p (id x) := hx
def family_O4 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O4 // ValidO4 p.val x})
theorem identity_O5 (p : O0) (x : O5) (hx : ValidO5 p x) : ValidO5 p (id x) := hx
def family_O5 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O5 // ValidO5 p.val x})
theorem identity_O6 (p : O0) (x : O6) (hx : ValidO6 p x) : ValidO6 p (id x) := hx
def family_O6 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O6 // ValidO6 p.val x})
theorem identity_O7 (p : O0) (x : O7) (hx : ValidO7 p x) : ValidO7 p (id x) := hx
def family_O7 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O7 // ValidO7 p.val x})
theorem identity_O8 (p : O0) (x : O8) (hx : ValidO8 p x) : ValidO8 p (id x) := hx
def family_O8 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O8 // ValidO8 p.val x})
def admissible_map_0 (p : O0) (hp : ValidParameters p) : {x : O1 // ValidO1 p x} → {y : O2 // ValidO2 p y} := fun x => ⟨map_0 p x.val, preserves_map_0 p x.val hp x.property⟩
theorem left_identity_map_0 (p : O0) (hp : ValidParameters p) : (admissible_map_0 p hp) ∘ id = admissible_map_0 p hp := rfl
theorem right_identity_map_0 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_0 p hp) = admissible_map_0 p hp := rfl
def family_map_0 : family_O1 ⟶ family_O2 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_0 p.val p.property)
theorem family_map_0_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (family_map_0.app ⟨p⟩ x).val = map_0 p.val x.val := rfl
def admissible_map_1 (p : O0) (hp : ValidParameters p) : {x : O2 // ValidO2 p x} → {y : O3 // ValidO3 p y} := fun x => ⟨map_1 p x.val, preserves_map_1 p x.val hp x.property⟩
theorem left_identity_map_1 (p : O0) (hp : ValidParameters p) : (admissible_map_1 p hp) ∘ id = admissible_map_1 p hp := rfl
theorem right_identity_map_1 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_1 p hp) = admissible_map_1 p hp := rfl
def family_map_1 : family_O2 ⟶ family_O3 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_1 p.val p.property)
theorem family_map_1_value (p : Parameters) (x : {x : O2 // ValidO2 p.val x}) : (family_map_1.app ⟨p⟩ x).val = map_1 p.val x.val := rfl
def admissible_map_2 (p : O0) (hp : ValidParameters p) : {x : O3 // ValidO3 p x} → {y : O4 // ValidO4 p y} := fun x => ⟨map_2 p x.val, preserves_map_2 p x.val hp x.property⟩
theorem left_identity_map_2 (p : O0) (hp : ValidParameters p) : (admissible_map_2 p hp) ∘ id = admissible_map_2 p hp := rfl
theorem right_identity_map_2 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_2 p hp) = admissible_map_2 p hp := rfl
def family_map_2 : family_O3 ⟶ family_O4 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_2 p.val p.property)
theorem family_map_2_value (p : Parameters) (x : {x : O3 // ValidO3 p.val x}) : (family_map_2.app ⟨p⟩ x).val = map_2 p.val x.val := rfl
def admissible_map_3 (p : O0) (hp : ValidParameters p) : {x : O4 // ValidO4 p x} → {y : O5 // ValidO5 p y} := fun x => ⟨map_3 p x.val, preserves_map_3 p x.val hp x.property⟩
theorem left_identity_map_3 (p : O0) (hp : ValidParameters p) : (admissible_map_3 p hp) ∘ id = admissible_map_3 p hp := rfl
theorem right_identity_map_3 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_3 p hp) = admissible_map_3 p hp := rfl
def family_map_3 : family_O4 ⟶ family_O5 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_3 p.val p.property)
theorem family_map_3_value (p : Parameters) (x : {x : O4 // ValidO4 p.val x}) : (family_map_3.app ⟨p⟩ x).val = map_3 p.val x.val := rfl
def admissible_map_4 (p : O0) (hp : ValidParameters p) : {x : O5 // ValidO5 p x} → {y : O6 // ValidO6 p y} := fun x => ⟨map_4 p x.val, preserves_map_4 p x.val hp x.property⟩
theorem left_identity_map_4 (p : O0) (hp : ValidParameters p) : (admissible_map_4 p hp) ∘ id = admissible_map_4 p hp := rfl
theorem right_identity_map_4 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_4 p hp) = admissible_map_4 p hp := rfl
def family_map_4 : family_O5 ⟶ family_O6 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_4 p.val p.property)
theorem family_map_4_value (p : Parameters) (x : {x : O5 // ValidO5 p.val x}) : (family_map_4.app ⟨p⟩ x).val = map_4 p.val x.val := rfl
def admissible_map_5 (p : O0) (hp : ValidParameters p) : {x : O6 // ValidO6 p x} → {y : O7 // ValidO7 p y} := fun x => ⟨map_5 p x.val, preserves_map_5 p x.val hp x.property⟩
theorem left_identity_map_5 (p : O0) (hp : ValidParameters p) : (admissible_map_5 p hp) ∘ id = admissible_map_5 p hp := rfl
theorem right_identity_map_5 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_5 p hp) = admissible_map_5 p hp := rfl
def family_map_5 : family_O6 ⟶ family_O7 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_5 p.val p.property)
theorem family_map_5_value (p : Parameters) (x : {x : O6 // ValidO6 p.val x}) : (family_map_5.app ⟨p⟩ x).val = map_5 p.val x.val := rfl
def admissible_map_6 (p : O0) (hp : ValidParameters p) : {x : O7 // ValidO7 p x} → {y : O8 // ValidO8 p y} := fun x => ⟨map_6 p x.val, preserves_map_6 p x.val hp x.property⟩
theorem left_identity_map_6 (p : O0) (hp : ValidParameters p) : (admissible_map_6 p hp) ∘ id = admissible_map_6 p hp := rfl
theorem right_identity_map_6 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_6 p hp) = admissible_map_6 p hp := rfl
def family_map_6 : family_O7 ⟶ family_O8 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_6 p.val p.property)
theorem family_map_6_value (p : Parameters) (x : {x : O7 // ValidO7 p.val x}) : (family_map_6.app ⟨p⟩ x).val = map_6 p.val x.val := rfl
def candidate_family : family_O1 ⟶ family_O8 := family_map_0 ≫ family_map_1 ≫ family_map_2 ≫ family_map_3 ≫ family_map_4 ≫ family_map_5 ≫ family_map_6
theorem candidate_family_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (candidate_family.app ⟨p⟩ x).val = Candidate p.val x.val := by
  simp only [candidate_family, NatTrans.comp_app, types_comp_apply, family_map_0_value, family_map_1_value, family_map_2_value, family_map_3_value, family_map_4_value, family_map_5_value, family_map_6_value, Candidate]
def reference_family : family_O1 ⟶ family_O8 := FormalGen.StaticFamily.ofMap (fun p x => ⟨FrozenReference p.val x.val, by
  rw [← candidate_equals_reference p.val x.val p.property x.property]
  rw [← candidate_family_value p x]
  exact (candidate_family.app ⟨p⟩ x).property⟩)
theorem family_commutes : candidate_family = reference_family := by
  apply NatTrans.ext
  funext p x
  apply Subtype.ext
  change (candidate_family.app ⟨p.as⟩ x).val = FrozenReference p.as.val x.val
  rw [candidate_family_value]
  exact candidate_equals_reference p.as.val x.val p.as.property x.property
theorem composition_associative {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) : (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
end LeanStaticComposition

#print axioms LeanStaticComposition.ValidParameters
#print axioms LeanStaticComposition.ValidO1
#print axioms LeanStaticComposition.ValidO2
#print axioms LeanStaticComposition.ValidO3
#print axioms LeanStaticComposition.ValidO4
#print axioms LeanStaticComposition.ValidO5
#print axioms LeanStaticComposition.ValidO6
#print axioms LeanStaticComposition.ValidO7
#print axioms LeanStaticComposition.ValidO8
#print axioms LeanStaticComposition.map_0
#print axioms LeanStaticComposition.map_1
#print axioms LeanStaticComposition.map_2
#print axioms LeanStaticComposition.map_3
#print axioms LeanStaticComposition.map_4
#print axioms LeanStaticComposition.map_5
#print axioms LeanStaticComposition.map_6
#print axioms LeanStaticComposition.Candidate
#print axioms LeanStaticComposition.FrozenReference
#print axioms LeanStaticComposition.defined_map_0
#print axioms LeanStaticComposition.preserves_map_0
#print axioms LeanStaticComposition.defined_map_1
#print axioms LeanStaticComposition.preserves_map_1
#print axioms LeanStaticComposition.defined_map_2
#print axioms LeanStaticComposition.preserves_map_2
#print axioms LeanStaticComposition.defined_map_3
#print axioms LeanStaticComposition.preserves_map_3
#print axioms LeanStaticComposition.defined_map_4
#print axioms LeanStaticComposition.preserves_map_4
#print axioms LeanStaticComposition.defined_map_5
#print axioms LeanStaticComposition.preserves_map_5
#print axioms LeanStaticComposition.defined_map_6
#print axioms LeanStaticComposition.preserves_map_6
#print axioms LeanStaticComposition.defined_reference
#print axioms LeanStaticComposition.nonempty_O1
#print axioms LeanStaticComposition.nonempty_O2
#print axioms LeanStaticComposition.nonempty_O3
#print axioms LeanStaticComposition.nonempty_O4
#print axioms LeanStaticComposition.nonempty_O5
#print axioms LeanStaticComposition.nonempty_O6
#print axioms LeanStaticComposition.nonempty_O7
#print axioms LeanStaticComposition.nonempty_O8
#print axioms LeanStaticComposition.units_0
#print axioms LeanStaticComposition.units_1
#print axioms LeanStaticComposition.units_2
#print axioms LeanStaticComposition.units_3
#print axioms LeanStaticComposition.units_4
#print axioms LeanStaticComposition.units_5
#print axioms LeanStaticComposition.units_6
#print axioms LeanStaticComposition.units_7
#print axioms LeanStaticComposition.candidate_equals_reference
#print axioms LeanStaticComposition.Parameters
#print axioms LeanStaticComposition.identity_O1
#print axioms LeanStaticComposition.family_O1
#print axioms LeanStaticComposition.identity_O2
#print axioms LeanStaticComposition.family_O2
#print axioms LeanStaticComposition.identity_O3
#print axioms LeanStaticComposition.family_O3
#print axioms LeanStaticComposition.identity_O4
#print axioms LeanStaticComposition.family_O4
#print axioms LeanStaticComposition.identity_O5
#print axioms LeanStaticComposition.family_O5
#print axioms LeanStaticComposition.identity_O6
#print axioms LeanStaticComposition.family_O6
#print axioms LeanStaticComposition.identity_O7
#print axioms LeanStaticComposition.family_O7
#print axioms LeanStaticComposition.identity_O8
#print axioms LeanStaticComposition.family_O8
#print axioms LeanStaticComposition.admissible_map_0
#print axioms LeanStaticComposition.left_identity_map_0
#print axioms LeanStaticComposition.right_identity_map_0
#print axioms LeanStaticComposition.family_map_0
#print axioms LeanStaticComposition.family_map_0_value
#print axioms LeanStaticComposition.admissible_map_1
#print axioms LeanStaticComposition.left_identity_map_1
#print axioms LeanStaticComposition.right_identity_map_1
#print axioms LeanStaticComposition.family_map_1
#print axioms LeanStaticComposition.family_map_1_value
#print axioms LeanStaticComposition.admissible_map_2
#print axioms LeanStaticComposition.left_identity_map_2
#print axioms LeanStaticComposition.right_identity_map_2
#print axioms LeanStaticComposition.family_map_2
#print axioms LeanStaticComposition.family_map_2_value
#print axioms LeanStaticComposition.admissible_map_3
#print axioms LeanStaticComposition.left_identity_map_3
#print axioms LeanStaticComposition.right_identity_map_3
#print axioms LeanStaticComposition.family_map_3
#print axioms LeanStaticComposition.family_map_3_value
#print axioms LeanStaticComposition.admissible_map_4
#print axioms LeanStaticComposition.left_identity_map_4
#print axioms LeanStaticComposition.right_identity_map_4
#print axioms LeanStaticComposition.family_map_4
#print axioms LeanStaticComposition.family_map_4_value
#print axioms LeanStaticComposition.admissible_map_5
#print axioms LeanStaticComposition.left_identity_map_5
#print axioms LeanStaticComposition.right_identity_map_5
#print axioms LeanStaticComposition.family_map_5
#print axioms LeanStaticComposition.family_map_5_value
#print axioms LeanStaticComposition.admissible_map_6
#print axioms LeanStaticComposition.left_identity_map_6
#print axioms LeanStaticComposition.right_identity_map_6
#print axioms LeanStaticComposition.family_map_6
#print axioms LeanStaticComposition.family_map_6_value
#print axioms LeanStaticComposition.candidate_family
#print axioms LeanStaticComposition.candidate_family_value
#print axioms LeanStaticComposition.reference_family
#print axioms LeanStaticComposition.family_commutes
#print axioms LeanStaticComposition.composition_associative
#print axioms FormalGen.StaticFamily.ofMap_id
#print axioms FormalGen.StaticFamily.ofMap_comp
#print axioms FormalGen.StaticFamily.ofMap_eq
#print axioms FormalGen.StaticFamily.product_fiber
#print axioms FormalGen.StaticFamily.copy
#print axioms FormalGen.StaticFamily.discard
#print axioms FormalGen.StaticFamily.monoidal
#print axioms FormalGen.StaticFamily.symmetric
