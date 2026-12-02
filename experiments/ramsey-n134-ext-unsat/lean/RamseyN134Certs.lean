import RamseyN134Certs.Defs
import RamseyN134Certs.CremerGraph
import RamseyN134Certs.CliqueCert
import RamseyN134Certs.RedCover_00
import RamseyN134Certs.RedCover_01
import RamseyN134Certs.RedCover_02
import RamseyN134Certs.RedCover_03
import RamseyN134Certs.RedCover_04
import RamseyN134Certs.BlueCover_00
import RamseyN134Certs.BlueCover_01
import RamseyN134Certs.BlueCover_02
import RamseyN134Certs.BlueCover_03
import RamseyN134Certs.BlueCover_04
import RamseyN134Certs.BlueCover_05
import RamseyN134Certs.BlueCover_06
import RamseyN134Certs.BlueCover_07
import RamseyN134Certs.BlueCover_08
import RamseyN134Certs.BlueCover_09
import RamseyN134Certs.BlueCover_10
import RamseyN134Certs.BlueCover_11
import RamseyN134Certs.BlueCover_12
import RamseyN134Certs.BlueCover_13
import RamseyN134Certs.BlueCover_14
import RamseyN134Certs.BlueCover_15
import RamseyN134Certs.BlueCover_16
import RamseyN134Certs.BlueCover_17

/-!
# Certified Ramsey Lower Bound `R(6, 8) ≥ 135` and 1-Vertex Extension CNF Soundness

Pure Lean 4 (`v4.33.1`, `Init` + `Std` only — zero Mathlib, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`).

Kernel-verified results:
1. `cremer_red_edges_eq_3913`: Cremer's 134-vertex graph has exactly 3,913 red edges.
2. `cremer_no_red_k6`: Cremer's 134-vertex graph contains NO red `K_6`
   (verified via 5 independent-set color-cover certificate modules).
3. `cremer_no_blue_k8`: Cremer's 134-vertex graph contains NO blue `K_8`
   (verified via 18 independent-set color-cover certificate modules).
4. `ramsey_6_8_gt_134`: `IsRamseyWitness 134 6 8 cremerGraph` (`R(6, 8) ≥ 135`).
5. `cremer_no_oneVertexExt_of_cnf_unsat`: any UNSAT proof of the exact `(K_5, K_7)`
   1-vertex extension CNF (certified by `cake_lpr` on `n134_ext.cnf` / `n134_ext.lrat`)
   mathematically proves Cremer's 134-vertex graph has NO 1-vertex `(6, 8)`-Ramsey extension.
-/

set_option autoImplicit false

namespace RamseyN134Certs
open RamseyN134Certs.Cremer

private def redTopCols : List (List Nat) := [[77, 121, 122, 109, 21, 34, 30], [113, 15, 71, 58, 67, 62, 131], [5, 70, 69, 48, 93, 105, 101], [8, 14, 112, 66, 85, 107, 90], [43, 22, 59, 65, 42, 104, 124]]
private def blueTopCols : List (List Nat) := [[103, 128, 133, 110, 124], [115, 102, 125, 123, 129], [13, 117, 111, 126, 122], [18, 11, 0, 26, 29], [27, 118, 9, 114, 99], [49, 105, 130, 120, 78], [98, 132, 101, 108]]

private theorem redTopCols_ok : checkIndepList 8 cremerRedMasks 5 redTopCols 0 = some 2751518402855445920363378542807974199584 := rfl
private theorem redFinal_sub : ((2751518402855445920363378542807974199584 &&& 2751518402855445920363378542807974199584) == 2751518402855445920363378542807974199584) = true := rfl

private theorem blueTopCols_ok : checkIndepList 8 cremerBlueMasks 7 blueTopCols 0 = some 18882248726189315158431088752492978383361 := rfl
private theorem blueFinal_sub : ((18882248726189315158431088752492978383361 &&& 18882248726189315158431088752492978383361) == 18882248726189315158431088752492978383361) = true := rfl

private theorem cremerRed_symm (u v : Fin 134) :
    (cremerRedMasks.get 8 u.val).testBit v.val = (cremerRedMasks.get 8 v.val).testBit u.val :=
  cremerGraph.symm u v

private theorem cremerBlue_symm (u v : Fin 134) :
    (cremerBlueMasks.get 8 u.val).testBit v.val = (cremerBlueMasks.get 8 v.val).testBit u.val := by
  by_cases huv : u.val = v.val
  · rw [huv]
  · rw [blueMask_testBit_of_complement 134 8 cremerRedMasks cremerBlueMasks cremer_blue_complement u v huv,
        blueMask_testBit_of_complement 134 8 cremerRedMasks cremerBlueMasks cremer_blue_complement v u (Ne.symm huv),
        cremerRed_symm u v]

private theorem all_in_full134 (v : Fin 134) : (21778071482940061661655974875633165533183 : Nat).testBit v.val = true := by
  have h1 : (21778071482940061661655974875633165533183 : Nat) = 2 ^ 134 - 1 := by decide
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true v.isLt

/-- Cremer's 134-vertex graph contains NO red `K_6` (100% kernel-verified, zero `native_decide`). -/
theorem cremer_no_red_k6 : ∀ S : List (Fin 134), S.length = 6 → ¬ IsClique cremerGraph true S := by
  intro S hlen hcl
  have hmc : IsMaskClique 134 8 cremerRedMasks S := hcl
  have h0 : ∀ v ∈ S, (21778071482940061661655974875633165533183 : Nat).testBit v.val = true := fun v _ => all_in_full134 v
  have h1 := checkBranchChunk_sound 134 8 cremerRedMasks cremerRed_symm 5 RedCover_chunk_00 _ _ RedCover_chunk_00_ok S hlen hmc h0
  have h2 := checkBranchChunk_sound 134 8 cremerRedMasks cremerRed_symm 5 RedCover_chunk_01 _ _ RedCover_chunk_01_ok S hlen hmc h1
  have h3 := checkBranchChunk_sound 134 8 cremerRedMasks cremerRed_symm 5 RedCover_chunk_02 _ _ RedCover_chunk_02_ok S hlen hmc h2
  have h4 := checkBranchChunk_sound 134 8 cremerRedMasks cremerRed_symm 5 RedCover_chunk_03 _ _ RedCover_chunk_03_ok S hlen hmc h3
  have h5 := checkBranchChunk_sound 134 8 cremerRedMasks cremerRed_symm 5 RedCover_chunk_04 _ _ RedCover_chunk_04_ok S hlen hmc h4
  exact noMaskClique_of_cover_final 134 8 cremerRedMasks cremerRed_symm 5 2751518402855445920363378542807974199584 2751518402855445920363378542807974199584 redTopCols redTopCols_ok redFinal_sub S hlen hmc h5

/-- Cremer's 134-vertex graph contains NO blue `K_8` (100% kernel-verified, zero `native_decide`). -/
theorem cremer_no_blue_k8 : ∀ T : List (Fin 134), T.length = 8 → ¬ IsClique cremerGraph false T := by
  intro T hlen hcl
  have hmc : IsMaskClique 134 8 cremerBlueMasks T := by
    refine ⟨hcl.1, fun u hu v hv huv => ?_⟩
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rw [blueMask_testBit_of_complement 134 8 cremerRedMasks cremerBlueMasks cremer_blue_complement u v hne]
    have hred : (cremerRedMasks.get 8 u.val).testBit v.val = false := hcl.2 u hu v hv huv
    rw [hred]; rfl
  have h0 : ∀ v ∈ T, (21778071482940061661655974875633165533183 : Nat).testBit v.val = true := fun v _ => all_in_full134 v
  have h1 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_00 _ _ BlueCover_chunk_00_ok T hlen hmc h0
  have h2 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_01 _ _ BlueCover_chunk_01_ok T hlen hmc h1
  have h3 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_02 _ _ BlueCover_chunk_02_ok T hlen hmc h2
  have h4 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_03 _ _ BlueCover_chunk_03_ok T hlen hmc h3
  have h5 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_04 _ _ BlueCover_chunk_04_ok T hlen hmc h4
  have h6 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_05 _ _ BlueCover_chunk_05_ok T hlen hmc h5
  have h7 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_06 _ _ BlueCover_chunk_06_ok T hlen hmc h6
  have h8 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_07 _ _ BlueCover_chunk_07_ok T hlen hmc h7
  have h9 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_08 _ _ BlueCover_chunk_08_ok T hlen hmc h8
  have h10 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_09 _ _ BlueCover_chunk_09_ok T hlen hmc h9
  have h11 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_10 _ _ BlueCover_chunk_10_ok T hlen hmc h10
  have h12 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_11 _ _ BlueCover_chunk_11_ok T hlen hmc h11
  have h13 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_12 _ _ BlueCover_chunk_12_ok T hlen hmc h12
  have h14 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_13 _ _ BlueCover_chunk_13_ok T hlen hmc h13
  have h15 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_14 _ _ BlueCover_chunk_14_ok T hlen hmc h14
  have h16 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_15 _ _ BlueCover_chunk_15_ok T hlen hmc h15
  have h17 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_16 _ _ BlueCover_chunk_16_ok T hlen hmc h16
  have h18 := checkBranchChunk_sound 134 8 cremerBlueMasks cremerBlue_symm 7 BlueCover_chunk_17 _ _ BlueCover_chunk_17_ok T hlen hmc h17
  exact noMaskClique_of_cover_final 134 8 cremerBlueMasks cremerBlue_symm 7 18882248726189315158431088752492978383361 18882248726189315158431088752492978383361 blueTopCols blueTopCols_ok blueFinal_sub T hlen hmc h18

/-- **Main Theorem (`ramsey_6_8_gt_134`):** Cremer's 134-vertex graph is a valid `(6, 8)`-Ramsey
lower-bound witness, formally certifying `R(6, 8) ≥ 135` in pure Lean 4 kernel! -/
theorem ramsey_6_8_gt_134 : IsRamseyWitness 134 6 8 cremerGraph :=
  ⟨cremer_no_red_k6, cremer_no_blue_k8⟩

/-- **One-Vertex Extension Barrier Theorem:** Any UNSAT proof of the exact `(K_5, K_7)` extension
CNF (`n134_ext.cnf`, certified by `cake_lpr` on `n134_ext.lrat`) rules out all 1-vertex
extensions of Cremer's 134-vertex graph to a 135-vertex `(6, 8)`-Ramsey graph. -/
theorem cremer_no_oneVertexExt_of_cnf_unsat (F : Std.Sat.CNF Nat)
    (hclauses : ∀ cl ∈ F.clauses,
      (∃ S : List (Fin 134), S.length + 1 = 6 ∧ IsClique cremerGraph true S ∧ cl = cliqueClause false S) ∨
      (∃ T : List (Fin 134), T.length + 1 = 8 ∧ IsClique cremerGraph false T ∧ cl = cliqueClause true T))
    (hunsat : F.Unsat) :
    ¬ HasOneVertexExtension cremerGraph 6 8 :=
  no_oneVertexExt_of_cnf_unsat cremerGraph F hclauses hunsat

end RamseyN134Certs
