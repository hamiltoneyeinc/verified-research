import SATReductions.TwoZeroP2
import SATReductions.TwoZeroP2Refine
import SATReductions.Global6P2Kill
import SATReductions.Nine
import Mathlib.Data.Finset.Max

/-!
Reductions for the two book Ramsey searches. All counts use integers.
Here H and B partition the vertices other than the root. The path parameter
p is the Euler characteristic of H, with each isolated vertex contributing one.
-/
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {R : Fin 32 → Fin 32 → Prop}

theorem lower314 (g : BookFree 32 3 14 R) : ¬AtMost R 10 := by
  intro b
  have ub : AtMost R 11 := fun i => (b i).trans (by decide)
  obtain ⟨i,hi⟩ := (low314 g ub).2.2
  have := b i
  omega

def Branches (R : Fin 32 → Fin 32 → Prop) :=
  (Regular R 11 ∧ ∃ i, edges R (H R i) % 3 ≠ 1 ∧
    (p R i = 0 ∨ p R i = 2 ∨ p R i = 3 ∨ p R i = 5 ∨ p R i = 6)) ∨
  (Floor R 10 ∧ ∃ i, MinimumK R i ∧ p R i ≤ 3 ∧ (p R i = 3 → K4 R (Low R 10))) ∨
  (∃ i, deg R i = 9 ∧ (Low R 9).card = 1 ∧ (Low R 10).card = 6 ∧
    (Low R 11).card = 25 ∧ T R 11 = 8 ∧ (∀ j ∈ H R i, c R i j = 2) ∧
    (∀ j ∈ B R i, deg R j = 11 ∧ c R i j = 3))

theorem threeBranches (g : BookFree 32 3 14 R) (ub : AtMost R 11) : Branches R := by
  by_cases a : ∃ i, deg R i = 9
  · obtain ⟨i,hi⟩ := a
    exact .inr (.inr ⟨i,hi,nineBranch g ub hi⟩)
  have lo : Floor R 10 := by
    intro i
    have := (low314 g ub).2.1 i
    have : deg R i ≠ 9 := fun hi => a ⟨i,hi⟩
    unfold t at *
    omega
  by_cases b : (Low R 10).Nonempty
  · obtain ⟨i,hi,mi⟩ := exists_min_image (Low R 10) (count R (Low R 10)) b
    have u : MinimumK R i := ⟨lowMem.mp hi,mi⟩
    exact .inr (.inl ⟨lo,i,u,minRoot g ub lo u⟩)
  have r : Regular R 11 := by
    intro i
    have : deg R i ≠ 10 := fun hi => b ⟨i,lowMem.mpr hi⟩
    have := lo i
    have := ub i
    omega
  exact .inl ⟨r,regularRoot g r⟩

structure Universal {n : ℕ} (G : Fin n → Fin n → Prop) (s : ℕ) : Prop where
  perimeter_bound : ∀ {u i j k l}, G u i → G u j → G u k → G u l →
    BluePair G i k → BluePair G j l →
    c G u i + c G u k ≤ 2 + localC G (H G u) i k →
    c G u j + c G u l ≤ 2 + localC G (H G u) j l →
    deg G u - 3 ≤ perimeter G u i j k l
  c4 : ∀ {u i j k l}, G u i → G u j → G u k → G u l →
    G i j → G j k → G k l → G i l → BluePair G i k → BluePair G j l → deg G u ≤ 7
  p4 : ∀ {u i j k l}, AtMost G (deg G u) → G u i → G u j → G u k → G u l →
    G i j → G j k → G k l → BluePair G i l → BluePair G i k → BluePair G j l →
    c G u i = 1 → c G u l = 1 → (n:ℤ) - s - 6 ≤ deg G u
  no_three : ∀ {u v i k x}, G u v → 8 ≤ deg G v → G u i → G u k →
    G v i → G v k → BluePair G i k → x ∈ B G u → ¬(G x i ∧ G x v ∧ G x k)
  edge_triples : 3 ∣ ∑ i, edges G (H G i)
  ordered_triangles : 6 ∣ ∑ i, ∑ j ∈ H G i, c G i j
  red_count : ∀ i j, c G i j = ((H G i ∩ H G j).card:ℤ)
  blue_count : ∀ {i j}, i ≠ j → ¬G i j → blue G i j = ((B G i ∩ B G j).card:ℤ)

theorem universal {n s : ℕ} {G : Fin n → Fin n → Prop} (g : BookFree n 3 s G)
    (a : Targets n s) : Universal G s where
  perimeter_bound := fun {_ _ _ _ _} => perimeterBound g a
  c4 := fun {_ _ _ _ _} => cycle4 g a
  p4 := fun {_ _ _ _ _} => path4 g a
  no_three := fun {_ _ _ _ _} => noThree g a
  edge_triples := mod3 g
  ordered_triangles := six g
  red_count := redCard G
  blue_count := fun {_ _} => blueCard g

structure Reductions314 (R : Fin 32 → Fin 32 → Prop) : Prop where
  degree : ¬AtMost R 10 ∧ AtMost R 18
  row_slack : ∀ i, w R 11 5 i = 12 - 6*t R 11 i - t R 11 i^2 - T R 11 + 2*S R 11 i
  total_slack : W R 11 5 = 384 - 16*T R 11 - 3*Q R 11 ∧ 0 ≤ W R 11 5
  nonnegative : ∀ i j, 0 ≤ E R 11 5 i j
  paths_bound : ∀ i, 0 ≤ p R i ∧ 2*p R i ≤ w R 11 5 i
  even : 2 ∣ T R 11
  low : AtMost R 11 → T R 11 ≤ 20 ∧ (∀ i, t R 11 i ≤ 2) ∧ ∃ i, deg R i = 11
  minimum_degree : AtMost R 11 → ∀ i, 9 ≤ deg R i
  split : AtMost R 11 → Branches R
  regular_root : Regular R 11 → ∃ i, edges R (H R i) % 3 ≠ 1 ∧
    (p R i = 0 ∨ p R i = 2 ∨ p R i = 3 ∨ p R i = 5 ∨ p R i = 6)
  no_short : Regular R 11 → ∀ {i L}, ClosedIn R i L → L.card = 3 → 2 ≤ edges R L → False
  c5 : Regular R 11 → ∀ {i L}, ClosedIn R i L → L.card = 5 → edges R L = 5 →
    ∀ x ∈ B R i, count R L x = 2
  prefix_rows : Regular R 11 → ∀ {u i j k l}, R u i → R u j → R u k → R u l →
    R i j → R j k → R k l → BluePair R i l → BluePair R i k → BluePair R j l →
    c R u i = 1 →
    (∀ x ∈ B R u, 1 ≤ mass R i j k l x ∧ mass R i j k l x ≤ 2) ∧
    ov R u i j = 1 ∧ ov R u i k = 3 ∧ ov R u i l = 4 ∧ ov R u j k = 1 ∧
    ov R u j l = 3 ∧ ov R u k l = 1
  pair_bound : AtMost R 11 → Floor R 10 →
    let a := T R 11
    let b := z R (Low R 10)
    F b a + F (10*a-b) (32-a) ≤ 3*a*(a-1)-b
  ten_table : AtMost R 11 → Floor R 10 → (∃ i, deg R i = 10) →
    T R 11 ≤ 12 ∧ Table (T R 11) (z R (Low R 10))
  ten_root : AtMost R 11 → Floor R 10 → ∀ {i}, deg R i = 10 →
    T R 11 / 2 - 2 ≤ count R (Low R 10) i ∧
    8 + T R 11 / 2 ≤ count R (Low R 10) i + edges R (H R i)
  minimum : AtMost R 11 → Floor R 10 → ∀ {i}, MinimumK R i →
    p R i ≤ 3 ∧ (p R i = 3 → K4 R (Low R 10))
  clique : AtMost R 11 → Floor R 10 → ∀ {L}, K4 R L →
    T R 11 = 4 ∧ L = Low R 10 ∧ ∀ i ∈ L, ∀ j ∈ H R i, 1 ≤ c R i j
  triangles : AtMost R 11 → Floor R 10 → ∀ {i L}, TriangleIn R i L →
    T R 11 = 4 ∧ (∀ M, TriangleIn R i M → M = L) ∧ ∀ j ∈ H R i, 1 ≤ c R i j
  nine : AtMost R 11 → ∀ {i}, deg R i = 9 →
    (Low R 9).card = 1 ∧ (Low R 10).card = 6 ∧ (Low R 11).card = 25 ∧
    T R 11 = 8 ∧ (∀ j ∈ H R i, c R i j = 2) ∧
    (∀ j ∈ B R i, deg R j = 11 ∧ c R i j = 3)

theorem reductions314 (g : BookFree 32 3 14 R) : Reductions314 R where
  degree := ⟨lower314 g,upper314 g⟩
  row_slack := row314 g
  total_slack := total314 g
  nonnegative := Esafe g (by decide)
  paths_bound := paths g (by decide)
  even := evenT g
  low := low314 g
  minimum_degree := fun m i => by
    have a := (low314 g m).2.1 i
    unfold t at a
    omega
  split := threeBranches g
  regular_root := regularRoot g
  no_short := fun r {_ _} => noC3P3 g r
  c5 := fun r {_ _} => cycle5 g r
  prefix_rows := fun r {_ _ _ _ _} => prefix4 g r
  pair_bound := by
    intro m lo
    rw [(tenData m lo).1]
    exact (pairBounds g (Low R 10) (fun _ hi => lowMem.mp hi)).1
  ten_table := tenTable g
  ten_root := fun m lo {_} => tenRoot g m lo
  minimum := fun m lo {_} => minRoot g m lo
  clique := fun m lo {_} => kFour g m lo
  triangles := fun m lo {_ _} => triangleExclusions g m lo
  nine := fun m {_} => nineBranch g m

structure Reductions315 (G : Fin 34 → Fin 34 → Prop) : Prop where
  degree : ¬AtMost G 11 ∧ AtMost G 19
  small_slack : W G 11 4 = 0 - 21*T G 11 - 3*Q G 11 ∧ 0 ≤ W G 11 4
  saturation : AtMost G 11 → W G 11 4 = 0 ∧ Regular G 11 ∧
    (∀ i j, G i j → c G i j = 2) ∧ (∑ i, ∑ j ∈ H G i, c G i j) = 748
  row_slack : ∀ i, w G 12 6 i = 18 - 5*t G 12 i - t G 12 i^2 - T G 12 + 2*S G 12 i
  total_slack : W G 12 6 = 612 - 15*T G 12 - 3*Q G 12 ∧ 0 ≤ W G 12 6
  nonnegative : ∀ i j, 0 ≤ E G 12 6 i j
  excl_four : AtMost G 12 → ∀ i, t G 12 i ≠ 4
  minimum_degree : AtMost G 12 → ∀ i, 9 ≤ deg G i
  low : AtMost G 12 → (∀ i, t G 12 i ≤ 3) ∧ ∀ i, ∀ j ∈ B G i, c G i j ≤ 6

theorem reductions315 {G : Fin 34 → Fin 34 → Prop} (g : BookFree 34 3 15 G) :
    Reductions315 G where
  degree := ⟨lower315 g,upper315 g⟩
  small_slack := totalsmall g
  saturation := saturation315 g
  row_slack := row315 g
  total_slack := total315 g
  nonnegative := Esafe g (by decide)
  excl_four := b315_d12_excl_t4 g
  minimum_degree := fun m i => by
    have a := (low315 g m).1 i
    unfold t at a
    omega
  low := low315 g

theorem sat_reductions_bundle :
    (∀ {n s : ℕ} {G : Fin n → Fin n → Prop}, BookFree n 3 s G → Targets n s → Universal G s) ∧
    (∀ {G : Fin 32 → Fin 32 → Prop}, BookFree 32 3 14 G → Reductions314 G) ∧
    (∀ {G : Fin 34 → Fin 34 → Prop}, BookFree 34 3 15 G → Reductions315 G) ∧
    (∀ {α : Type} (L : Finset α) (f : α → ℤ) (q : ℤ),
      0 ≤ ∑ i ∈ L, (f i - q)*(f i - q - 1)) ∧
    (∀ a b, Table a b ↔ ∃ y, b ≤ y ∧ Feasible a y) :=
  ⟨fun {_ _ _} => universal, fun {_} => reductions314, fun {_} => reductions315,
    fun {_} => integer_convexity, exactTable⟩

theorem b315_breakthroughs_bundle :
    (type_of% @three_col_bound) ∧
    (type_of% @four_col_bound) ∧
    (type_of% @b315_high_cycle_impossible) ∧
    (type_of% @b315_d12_C5_impossible) ∧
    (type_of% @b315_d12_cycle_dist3) ∧
    (type_of% @b315_d12_C6_forced) ∧
    (type_of% @b315_high_cycle_elim) ∧
    (type_of% @b315_d12_C5_elim) ∧
    (type_of% @«d12_P1+P1+P1+P1+C5+C3») ∧
    (type_of% @«d12_P2+P2+P2+P1+C5») ∧
    (type_of% @«d13_P1+P1+P1+C10») ∧
    (type_of% @«d13_P1+P1+P1+P1+C9») ∧
    (type_of% @«d13_P1+P1+P1+P1+P1+C8») ∧
    (type_of% @«d13_P2+P1+P1+P1+P1+P1+C6») ∧
    (type_of% @«d14_P1+P1+P1+P1+C10») ∧
    (type_of% @«d14_P1+P1+P1+P1+P1+C9») ∧
    (type_of% @«d14_P1+P1+P1+P1+P1+P1+C8») ∧
    (type_of% @b315_d12_C6_matrix_complete) ∧
    (type_of% @b315_d12_C7_matrix_complete) ∧
    (type_of% @b315_d12_Ck_4col_complete) ∧
    (type_of% @block_row_and_aut_lex_exists) :=
  ⟨@three_col_bound, @four_col_bound,
    @b315_high_cycle_impossible, @b315_d12_C5_impossible,
    @b315_d12_cycle_dist3, @b315_d12_C6_forced,
    @b315_high_cycle_elim, @b315_d12_C5_elim,
    @«d12_P1+P1+P1+P1+C5+C3», @«d12_P2+P2+P2+P1+C5»,
    @«d13_P1+P1+P1+C10», @«d13_P1+P1+P1+P1+C9»,
    @«d13_P1+P1+P1+P1+P1+C8», @«d13_P2+P1+P1+P1+P1+P1+C6»,
    @«d14_P1+P1+P1+P1+C10», @«d14_P1+P1+P1+P1+P1+C9»,
    @«d14_P1+P1+P1+P1+P1+P1+C8», @b315_d12_C6_matrix_complete,
    @b315_d12_C7_matrix_complete, @b315_d12_Ck_4col_complete,
    @block_row_and_aut_lex_exists⟩

theorem b315_two_zero_p2_bundle :
    (type_of% @p2_overlap_lower) ∧
    (type_of% @p2_six_deficit_le_4) ∧
    (type_of% @p2_five_p1_two_deficit_le_3) ∧
    (type_of% @TwoZeroP2.perm_bijective) ∧
    (type_of% @TwoZeroP2.perm_preserves_blocks) ∧
    (type_of% @TwoZeroP2.perm_complete) ∧
    (type_of% @TwoZeroP2.histogram_feasible) ∧
    (type_of% @TwoZeroP2.distinct_orbits) ∧
    (type_of% @b315_d12_two_zero_p2_complete) ∧
    (type_of% @b315_d12_6P2_reduces_to_20) ∧
    (type_of% @b315_d12_5P2_2P1_reduces_to_20) :=
  ⟨@p2_overlap_lower, @p2_six_deficit_le_4, @p2_five_p1_two_deficit_le_3,
    @TwoZeroP2.perm_bijective, @TwoZeroP2.perm_preserves_blocks, @TwoZeroP2.perm_complete,
    @TwoZeroP2.histogram_feasible, @TwoZeroP2.distinct_orbits,
    @b315_d12_two_zero_p2_complete, @b315_d12_6P2_reduces_to_20,
    @b315_d12_5P2_2P1_reduces_to_20⟩

theorem b315_two_zero_p2_refine_bundle :
    (type_of% @b315_d12_5P2_2P1_reduces_to_26) ∧
    (type_of% @b315_d12_6P2_reduces_to_22) ∧
    (type_of% @TwoZeroP2.ov56_invariant) ∧
    (type_of% @TwoZeroP2.all_other_ov_invariant) :=
  ⟨@b315_d12_5P2_2P1_reduces_to_26, @b315_d12_6P2_reduces_to_22,
    @TwoZeroP2.ov56_invariant, @TwoZeroP2.all_other_ov_invariant⟩

theorem b315_global_6p2_bundle :
    (type_of% @b315_d12_6P2_local) ∧
    (type_of% @b315_d12_6P2_all_roots) ∧
    (type_of% @b315_d12_6P2_global_kill) :=
  ⟨@b315_d12_6P2_local, @b315_d12_6P2_all_roots, @b315_d12_6P2_global_kill⟩

end SATReductions
