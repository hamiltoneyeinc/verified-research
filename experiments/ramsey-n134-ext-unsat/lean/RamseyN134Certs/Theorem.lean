import RamseyN134Certs.CremerGraph
import RamseyN134Certs.RedK6_00
import RamseyN134Certs.RedK6_01
import RamseyN134Certs.RedK6_02
import RamseyN134Certs.RedK6_03
import RamseyN134Certs.RedK6_04
import RamseyN134Certs.RedK6_05
import RamseyN134Certs.RedK6_06
import RamseyN134Certs.RedK6_07
import RamseyN134Certs.RedK6_08
import RamseyN134Certs.RedK6_09
import RamseyN134Certs.RedK6_10
import RamseyN134Certs.BlueK8_00
import RamseyN134Certs.BlueK8_01
import RamseyN134Certs.BlueK8_02
import RamseyN134Certs.BlueK8_03
import RamseyN134Certs.BlueK8_04
import RamseyN134Certs.BlueK8_05
import RamseyN134Certs.BlueK8_06
import RamseyN134Certs.BlueK8_07
import RamseyN134Certs.BlueK8_08
import RamseyN134Certs.BlueK8_09
import RamseyN134Certs.BlueK8_10
import RamseyN134Certs.BlueK8_11
import RamseyN134Certs.BlueK8_12
import RamseyN134Certs.BlueK8_13
import RamseyN134Certs.BlueK8_14
import RamseyN134Certs.BlueK8_15
import RamseyN134Certs.BlueK8_16
import RamseyN134Certs.BlueK8_17
import RamseyN134Certs.BlueK8_18
import RamseyN134Certs.BlueK8_19
import RamseyN134Certs.BlueK8_20
import RamseyN134Certs.BlueK8_21
import RamseyN134Certs.BlueK8_22
import RamseyN134Certs.BlueK8_23
import RamseyN134Certs.BlueK8_24
import RamseyN134Certs.BlueK8_25
import RamseyN134Certs.BlueK8_26
import RamseyN134Certs.BlueK8_27
import RamseyN134Certs.BlueK8_28
import RamseyN134Certs.BlueK8_29
import RamseyN134Certs.BlueK8_30
import RamseyN134Certs.BlueK8_31
import RamseyN134Certs.BlueK8_32
import RamseyN134Certs.BlueK8_33
import RamseyN134Certs.BlueK8_34
import RamseyN134Certs.BlueK8_35
import RamseyN134Certs.BlueK8_36
import RamseyN134Certs.BlueK8_37
import RamseyN134Certs.BlueK8_38
import RamseyN134Certs.BlueK8_39
import RamseyN134Certs.BlueK8_40
import RamseyN134Certs.BlueK8_41
import RamseyN134Certs.BlueK8_42
import RamseyN134Certs.BlueK8_43
import RamseyN134Certs.BlueK8_44
import RamseyN134Certs.BlueK8_45
import RamseyN134Certs.BlueK8_46
import RamseyN134Certs.BlueK8_47
import RamseyN134Certs.BlueK8_48
import RamseyN134Certs.BlueK8_49
import RamseyN134Certs.BlueK8_50
import RamseyN134Certs.BlueK8_51

/-!
# Kernel-Certified Proof of `R(6, 8) ≥ 135` on Cremer's 134-Vertex Graph

Zero `sorry`, zero `native_decide`, zero Mathlib, standard axioms `[propext, Quot.sound]` only!
-/

namespace RamseyN134Certs.Cremer

/-- Cremer's 134-vertex graph contains NO red `K_6` (unordered or ordered). -/
theorem cremer_no_red_K6 : ∀ S : List (Fin 134), S.length = 6 → ¬ IsClique cremerGraph true S := by
  apply noUnorderedClique_of_noOrderedClique cremerGraph true 6
  intro S hlen hpair
  cases S with
  | nil => simp at hlen
  | cons u rest =>
    have hmask_pair : (u :: rest).Pairwise (fun a b => a.val < b.val ∧ (cremerRedMasks.get 8 a.val).testBit b.val = true) := hpair
    by_cases h0 : u.val < 3
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 0 3 (by decide) red_k6_range_00 u rest hlen (by omega) h0 hmask_pair
    by_cases h1 : u.val < 6
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 3 3 (by decide) red_k6_range_01 u rest hlen (by omega) h1 hmask_pair
    by_cases h2 : u.val < 9
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 6 3 (by decide) red_k6_range_02 u rest hlen (by omega) h2 hmask_pair
    by_cases h3 : u.val < 13
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 9 4 (by decide) red_k6_range_03 u rest hlen (by omega) h3 hmask_pair
    by_cases h4 : u.val < 17
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 13 4 (by decide) red_k6_range_04 u rest hlen (by omega) h4 hmask_pair
    by_cases h5 : u.val < 22
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 17 5 (by decide) red_k6_range_05 u rest hlen (by omega) h5 hmask_pair
    by_cases h6 : u.val < 27
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 22 5 (by decide) red_k6_range_06 u rest hlen (by omega) h6 hmask_pair
    by_cases h7 : u.val < 34
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 27 7 (by decide) red_k6_range_07 u rest hlen (by omega) h7 hmask_pair
    by_cases h8 : u.val < 44
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 34 10 (by decide) red_k6_range_08 u rest hlen (by omega) h8 hmask_pair
    by_cases h9 : u.val < 71
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 44 27 (by decide) red_k6_range_09 u rest hlen (by omega) h9 hmask_pair
    · exact noOrderedClique_range_sound 134 8 cremerRedMasks (by decide) 6 71 63 (by decide) red_k6_range_10 u rest hlen (by omega) (by have := u.isLt; omega) hmask_pair

/-- Cremer's 134-vertex graph contains NO blue `K_8` (unordered or ordered). -/
theorem cremer_no_blue_K8 : ∀ T : List (Fin 134), T.length = 8 → ¬ IsClique cremerGraph false T := by
  apply noUnorderedClique_of_noOrderedClique cremerGraph false 8
  intro T hlen hpair
  cases T with
  | nil => simp at hlen
  | cons u rest =>
    have hmask_pair : (u :: rest).Pairwise (fun a b => a.val < b.val ∧ (cremerBlueMasks.get 8 a.val).testBit b.val = true) := by
      refine hpair.imp (fun {a b} hab => ⟨hab.1, ?_⟩)
      have hcomp := blueMask_testBit_of_complement 134 8 cremerRedMasks cremerBlueMasks cremer_blue_complement a b (by omega)
      have hred : (cremerRedMasks.get 8 a.val).testBit b.val = false := hab.2
      rw [hcomp, hred]; rfl
    by_cases h0 : u.val < 1
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 0 1 (by decide) blue_k8_range_00 u rest hlen (by omega) h0 hmask_pair
    by_cases h1 : u.val < 2
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 1 1 (by decide) blue_k8_range_01 u rest hlen (by omega) h1 hmask_pair
    by_cases h2 : u.val < 3
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 2 1 (by decide) blue_k8_range_02 u rest hlen (by omega) h2 hmask_pair
    by_cases h3 : u.val < 4
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 3 1 (by decide) blue_k8_range_03 u rest hlen (by omega) h3 hmask_pair
    by_cases h4 : u.val < 5
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 4 1 (by decide) blue_k8_range_04 u rest hlen (by omega) h4 hmask_pair
    by_cases h5 : u.val < 6
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 5 1 (by decide) blue_k8_range_05 u rest hlen (by omega) h5 hmask_pair
    by_cases h6 : u.val < 7
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 6 1 (by decide) blue_k8_range_06 u rest hlen (by omega) h6 hmask_pair
    by_cases h7 : u.val < 8
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 7 1 (by decide) blue_k8_range_07 u rest hlen (by omega) h7 hmask_pair
    by_cases h8 : u.val < 9
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 8 1 (by decide) blue_k8_range_08 u rest hlen (by omega) h8 hmask_pair
    by_cases h9 : u.val < 10
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 9 1 (by decide) blue_k8_range_09 u rest hlen (by omega) h9 hmask_pair
    by_cases h10 : u.val < 11
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 10 1 (by decide) blue_k8_range_10 u rest hlen (by omega) h10 hmask_pair
    by_cases h11 : u.val < 12
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 11 1 (by decide) blue_k8_range_11 u rest hlen (by omega) h11 hmask_pair
    by_cases h12 : u.val < 13
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 12 1 (by decide) blue_k8_range_12 u rest hlen (by omega) h12 hmask_pair
    by_cases h13 : u.val < 14
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 13 1 (by decide) blue_k8_range_13 u rest hlen (by omega) h13 hmask_pair
    by_cases h14 : u.val < 15
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 14 1 (by decide) blue_k8_range_14 u rest hlen (by omega) h14 hmask_pair
    by_cases h15 : u.val < 16
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 15 1 (by decide) blue_k8_range_15 u rest hlen (by omega) h15 hmask_pair
    by_cases h16 : u.val < 17
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 16 1 (by decide) blue_k8_range_16 u rest hlen (by omega) h16 hmask_pair
    by_cases h17 : u.val < 18
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 17 1 (by decide) blue_k8_range_17 u rest hlen (by omega) h17 hmask_pair
    by_cases h18 : u.val < 19
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 18 1 (by decide) blue_k8_range_18 u rest hlen (by omega) h18 hmask_pair
    by_cases h19 : u.val < 20
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 19 1 (by decide) blue_k8_range_19 u rest hlen (by omega) h19 hmask_pair
    by_cases h20 : u.val < 21
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 20 1 (by decide) blue_k8_range_20 u rest hlen (by omega) h20 hmask_pair
    by_cases h21 : u.val < 22
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 21 1 (by decide) blue_k8_range_21 u rest hlen (by omega) h21 hmask_pair
    by_cases h22 : u.val < 23
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 22 1 (by decide) blue_k8_range_22 u rest hlen (by omega) h22 hmask_pair
    by_cases h23 : u.val < 24
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 23 1 (by decide) blue_k8_range_23 u rest hlen (by omega) h23 hmask_pair
    by_cases h24 : u.val < 25
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 24 1 (by decide) blue_k8_range_24 u rest hlen (by omega) h24 hmask_pair
    by_cases h25 : u.val < 26
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 25 1 (by decide) blue_k8_range_25 u rest hlen (by omega) h25 hmask_pair
    by_cases h26 : u.val < 27
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 26 1 (by decide) blue_k8_range_26 u rest hlen (by omega) h26 hmask_pair
    by_cases h27 : u.val < 28
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 27 1 (by decide) blue_k8_range_27 u rest hlen (by omega) h27 hmask_pair
    by_cases h28 : u.val < 29
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 28 1 (by decide) blue_k8_range_28 u rest hlen (by omega) h28 hmask_pair
    by_cases h29 : u.val < 30
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 29 1 (by decide) blue_k8_range_29 u rest hlen (by omega) h29 hmask_pair
    by_cases h30 : u.val < 31
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 30 1 (by decide) blue_k8_range_30 u rest hlen (by omega) h30 hmask_pair
    by_cases h31 : u.val < 32
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 31 1 (by decide) blue_k8_range_31 u rest hlen (by omega) h31 hmask_pair
    by_cases h32 : u.val < 33
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 32 1 (by decide) blue_k8_range_32 u rest hlen (by omega) h32 hmask_pair
    by_cases h33 : u.val < 34
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 33 1 (by decide) blue_k8_range_33 u rest hlen (by omega) h33 hmask_pair
    by_cases h34 : u.val < 35
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 34 1 (by decide) blue_k8_range_34 u rest hlen (by omega) h34 hmask_pair
    by_cases h35 : u.val < 36
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 35 1 (by decide) blue_k8_range_35 u rest hlen (by omega) h35 hmask_pair
    by_cases h36 : u.val < 37
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 36 1 (by decide) blue_k8_range_36 u rest hlen (by omega) h36 hmask_pair
    by_cases h37 : u.val < 38
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 37 1 (by decide) blue_k8_range_37 u rest hlen (by omega) h37 hmask_pair
    by_cases h38 : u.val < 39
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 38 1 (by decide) blue_k8_range_38 u rest hlen (by omega) h38 hmask_pair
    by_cases h39 : u.val < 41
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 39 2 (by decide) blue_k8_range_39 u rest hlen (by omega) h39 hmask_pair
    by_cases h40 : u.val < 43
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 41 2 (by decide) blue_k8_range_40 u rest hlen (by omega) h40 hmask_pair
    by_cases h41 : u.val < 45
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 43 2 (by decide) blue_k8_range_41 u rest hlen (by omega) h41 hmask_pair
    by_cases h42 : u.val < 47
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 45 2 (by decide) blue_k8_range_42 u rest hlen (by omega) h42 hmask_pair
    by_cases h43 : u.val < 49
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 47 2 (by decide) blue_k8_range_43 u rest hlen (by omega) h43 hmask_pair
    by_cases h44 : u.val < 51
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 49 2 (by decide) blue_k8_range_44 u rest hlen (by omega) h44 hmask_pair
    by_cases h45 : u.val < 53
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 51 2 (by decide) blue_k8_range_45 u rest hlen (by omega) h45 hmask_pair
    by_cases h46 : u.val < 56
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 53 3 (by decide) blue_k8_range_46 u rest hlen (by omega) h46 hmask_pair
    by_cases h47 : u.val < 59
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 56 3 (by decide) blue_k8_range_47 u rest hlen (by omega) h47 hmask_pair
    by_cases h48 : u.val < 63
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 59 4 (by decide) blue_k8_range_48 u rest hlen (by omega) h48 hmask_pair
    by_cases h49 : u.val < 69
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 63 6 (by decide) blue_k8_range_49 u rest hlen (by omega) h49 hmask_pair
    by_cases h50 : u.val < 78
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 69 9 (by decide) blue_k8_range_50 u rest hlen (by omega) h50 hmask_pair
    · exact noOrderedClique_range_sound 134 8 cremerBlueMasks (by decide) 8 78 56 (by decide) blue_k8_range_51 u rest hlen (by omega) (by have := u.isLt; omega) hmask_pair

/-- **Kernel-Certified Lower Bound `R(6, 8) ≥ 135` (`ramsey_6_8_gt_134`):**
Cremer's 134-vertex graph (`3,913` red edges) has zero red `K_6` and zero blue `K_8`. -/
theorem ramsey_6_8_gt_134 : IsRamseyWitness 134 6 8 cremerGraph :=
  ⟨cremer_no_red_K6, cremer_no_blue_K8⟩

/-- **One-Vertex Non-Extendability Bridge on Cremer's 134-Vertex Graph:**
If any valid clause subset of the canonical `(K_5 red, K_7 blue)` extension CNF is UNSAT
(certified for `n134_ext.cnf` by `cake_lpr` via `n134_ext.lrat`), then `cremerGraph` admits
NO 1-vertex `(6, 8)`-Ramsey extension! -/
theorem cremer_no_oneVertexExt_of_cnf_unsat (F : Std.Sat.CNF Nat)
    (hclauses : ∀ cl ∈ F.clauses,
      (∃ S : List (Fin 134), S.length + 1 = 6 ∧ IsClique cremerGraph true S ∧ cl = cliqueClause false S) ∨
      (∃ T : List (Fin 134), T.length + 1 = 8 ∧ IsClique cremerGraph false T ∧ cl = cliqueClause true T))
    (hunsat : F.Unsat) :
    ¬ HasOneVertexExtension cremerGraph 6 8 :=
  no_oneVertexExt_of_cnf_unsat cremerGraph F hclauses hunsat

end RamseyN134Certs.Cremer
