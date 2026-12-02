import RamseyN134Certs.Defs

/-!
# Verified Independent-Set Color-Cover Clique-Free Certificates (`CliqueCert`)

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`,
zero `Classical.choice`: axioms `[propext, Quot.sound]` only).

Proves `CliqueCert.sound`: any finite graph `G` (represented by a symmetric `MaskTree`)
admitting a valid independent-set color-cover certificate of parameter `k` over bitmask `S`
contains NO `k`-clique inside `S`.

Why this works in seconds for Cremer's 134-vertex Ramsey `(6, 8)` graph:
- At each node `(k, S)`, a greedy DSATUR coloring covers most of `S` with at most `k - 1`
  independent sets `I_0, ..., I_{m-1}` (`m < k`).
- Any `k`-clique `C ⊆ S` cannot lie inside `⋃ I_j` (by Pigeonhole Principle: at most one
  vertex of `C` can occupy each independent set).
- Therefore `C` must hit one of the few uncovered vertices `u ∈ branches`; taking the first
  such `u`, `C.erase u` is a `(k - 1)`-clique inside `(rem \ {u}) ∩ N(u)`.
- This compresses the 2.53M-node blind DFS for blue `K_8` to 17.5k color-cover nodes
  that verify in pure Lean 4 kernel in seconds!
-/

namespace RamseyN134Certs

/-- Bitmask-clique predicate directly over a `MaskTree` (matching `SimpleGraph` edges). -/
def IsMaskClique (n d : Nat) (adj : MaskTree) (C : List (Fin n)) : Prop :=
  C.Nodup ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (adj.get d u.val).testBit v.val = true

/-- Clear bit `u` from `Nat` bitmask `m` using pure bitwise XOR/AND. -/
@[inline] def clearBit (m u : Nat) : Nat :=
  m ^^^ (m &&& (1 <<< u))

private theorem testBit_one_shl_eq (u x : Nat) :
    (1 <<< u).testBit x = decide (x = u) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : x = u
  · subst h; simp
  · by_cases hle : u ≤ x
    · have hne : x - u ≠ 0 := by omega
      cases hd : x - u with
      | zero => omega
      | succ m =>
        have h1 : (1 : Nat).testBit (m + 1) = false := by rw [Nat.testBit_succ]; simp
        simp [hle, h, h1]
    · simp [hle, h]

theorem testBit_clearBit (m u x : Nat) :
    (clearBit m u).testBit x = (m.testBit x && decide (x ≠ u)) := by
  unfold clearBit
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_one_shl_eq]
  by_cases h : x = u
  · subst h; simp
  · simp [h]

theorem testBit_of_subsetMask {a b : Nat} (h : ((a &&& b) == a) = true) {x : Nat}
    (hx : a.testBit x = true) : b.testBit x = true := by
  have heq : a &&& b = a := eq_of_beq h
  have h2 : (a &&& b).testBit x = true := by rw [heq]; exact hx
  rw [Nat.testBit_and, Bool.and_eq_true] at h2
  exact h2.2

/-- Independent-set checker: validates that every `v ∈ vs` has no `adj`-neighbor already in `acc`,
returning the union bitmask `some (acc ||| ⋃ {1 <<< v})`.
Skips `adj.get` for the very first vertex when `acc = 0`! -/
def checkIndepAux (d : Nat) (adj : MaskTree) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    if (adj.get d v &&& acc) == 0 then
      checkIndepAux d adj vs (acc ||| (1 <<< v))
    else none

def checkIndep (d : Nat) (adj : MaskTree) : List Nat → Option Nat
  | [] => some 0
  | v :: vs => checkIndepAux d adj vs (1 <<< v)

/-- Check a list of at most `maxCols` independent sets and return their union bitmask. -/
def checkIndepList (d : Nat) (adj : MaskTree) : Nat → List (List Nat) → Nat → Option Nat
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | m + 1, c :: cs, acc =>
    match checkIndep d adj c with
    | none => none
    | some cm => checkIndepList d adj m cs (acc ||| cm)

/-- Inductive color-cover clique-free proof tree. -/
inductive CliqueCert where
  | empty : CliqueCert
  | cover (cols : List (List Nat)) (branches : List (Nat × CliqueCert)) : CliqueCert

/-- Verify each `(u, sub)` branch sequentially removing `u` from `rem`, and confirm
the final remainder is covered by `R` (the union of `≤ k'` independent sets).
Structurally recursive on `branches` for fast kernel reduction! -/
def checkBranches (d : Nat) (adj : MaskTree) (subCheck : Nat → CliqueCert → Bool)
    (rem R : Nat) : List (Nat × CliqueCert) → Bool
  | [] => (rem &&& R) == rem
  | (u, sub) :: rest =>
    let rem' := clearBit rem u
    if subCheck (rem' &&& adj.get d u) sub then
      checkBranches d adj subCheck rem' R rest
    else false

/-- Verify a `CliqueCert` proving that no `k`-clique lies inside bitmask `S`.
Structurally recursive on `k` (zero well-founded recursion overhead in the kernel!). -/
def checkCert (d : Nat) (adj : MaskTree) : Nat → Nat → CliqueCert → Bool
  | 0, _, _ => false
  | _ + 1, S, .empty => S == 0
  | k' + 1, S, .cover cols branches =>
    match checkIndepList d adj k' cols 0 with
    | none => false
    | some R => checkBranches d adj (checkCert d adj k') S R branches

/-! ### Soundness of `checkIndep` and Independent-Set Pigeonhole -/

/-- A bitmask `m` is an independent set in `adj` on `Fin n`. -/
def IsIndepMask (n d : Nat) (adj : MaskTree) (m : Nat) : Prop :=
  ∀ u v : Fin n, u ≠ v → m.testBit u.val = true → m.testBit v.val = true →
    (adj.get d u.val).testBit v.val = false

private theorem checkIndepAux_sound (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val) :
    ∀ vs acc res,
      IsIndepMask n d adj acc →
      checkIndepAux d adj vs acc = some res →
      IsIndepMask n d adj res := by
  intro vs
  induction vs with
  | nil =>
    intro acc res hind h
    simp [checkIndepAux] at h
    subst h
    exact hind
  | cons w ws ih =>
    intro acc res hind h
    unfold checkIndepAux at h
    split at h
    · rename_i hzero
      have hz : (adj.get d w &&& acc) = 0 := eq_of_beq hzero
      apply ih (acc ||| (1 <<< w)) res ?_ h
      intro u v huv hu hv
      rw [Nat.testBit_or, testBit_one_shl_eq, Bool.or_eq_true] at hu hv
      rcases hu with hu_acc | hu_w
      · rcases hv with hv_acc | hv_w
        · exact hind u v huv hu_acc hv_acc
        · have hvw : v.val = w := of_decide_eq_true hv_w
          rw [hsym u v, hvw]
          have hbit : (adj.get d w &&& acc).testBit u.val = false := by rw [hz]; simp
          rw [Nat.testBit_and, hu_acc, Bool.and_true] at hbit
          exact hbit
      · have huw : u.val = w := of_decide_eq_true hu_w
        rcases hv with hv_acc | hv_w
        · rw [huw]
          have hbit : (adj.get d w &&& acc).testBit v.val = false := by rw [hz]; simp
          rw [Nat.testBit_and, hv_acc, Bool.and_true] at hbit
          exact hbit
        · have hvw : v.val = w := of_decide_eq_true hv_w
          exact False.elim (huv (Fin.ext (huw.trans hvw.symm)))
    · cases h

private theorem checkIndep_sound (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val)
    (vs : List Nat) (res : Nat) (h : checkIndep d adj vs = some res) :
    IsIndepMask n d adj res := by
  cases vs with
  | nil =>
    simp [checkIndep] at h
    subst h
    intro u _ _ hu; simp at hu
  | cons w ws =>
    unfold checkIndep at h
    apply checkIndepAux_sound n d adj hsym ws (1 <<< w) res ?_ h
    intro u v huv hu hv
    rw [testBit_one_shl_eq] at hu hv
    have huw : u.val = w := of_decide_eq_true hu
    have hvw : v.val = w := of_decide_eq_true hv
    exact False.elim (huv (Fin.ext (huw.trans hvw.symm)))

/-- Any clique `C` has at most ONE vertex inside an independent set `m`, so filtering out `m`
removes at most 1 element from `C`! -/
private theorem filter_not_indep_length {n d : Nat} {adj : MaskTree} {m : Nat}
    (hind : IsIndepMask n d adj m)
    {C : List (Fin n)} (hcl : IsMaskClique n d adj C) :
    C.length ≤ (C.filter (fun v => !m.testBit v.val)).length + 1 := by
  induction C with
  | nil => simp
  | cons x xs ih =>
    rcases hcl with ⟨hnodup, hadj⟩
    cases hnodup with
    | cons hx_ne hnodup_xs =>
      have hsub : IsMaskClique n d adj xs :=
        ⟨hnodup_xs, fun u hu v hv huv =>
          hadj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) huv⟩
      cases hmx : m.testBit x.val with
      | false =>
        have hstep := ih hsub
        simp [List.filter, hmx]
        omega
      | true =>
        -- Since `x ∈ m`, NO `y ∈ xs` can be in `m` (because `x` and `y` are adjacent!)
        have hall_out : ∀ y ∈ xs, m.testBit y.val = false := by
          intro y hy
          cases hmy : m.testBit y.val with
          | false => rfl
          | true =>
            have hxy : x ≠ y := hx_ne y hy
            have hedge := hadj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hxy
            have hno := hind x y hxy hmx hmy
            rw [hedge] at hno
            cases hno
        have hfilt : xs.filter (fun v => !m.testBit v.val) = xs := by
          apply List.filter_eq_self.mpr
          intro y hy
          simp [hall_out y hy]
        simp [List.filter, hmx, hfilt]

private theorem subclique_filter {n d : Nat} {adj : MaskTree} {C : List (Fin n)}
    (p : Fin n → Bool) (hcl : IsMaskClique n d adj C) :
    IsMaskClique n d adj (C.filter p) := by
  refine ⟨hcl.1.filter p, fun u hu v hv huv => ?_⟩
  exact hcl.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 huv

/-- **Independent-Set Pigeonhole Theorem (`checkIndepList_sound`):**
If `checkIndepList d adj m cols acc = some R`, then any clique `C` covered by `R` satisfies:
either `C` contains a vertex in `acc`, OR `C.length ≤ m`! -/
private theorem checkIndepList_sound (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val) :
    ∀ m cols acc R,
      checkIndepList d adj m cols acc = some R →
      ∀ C : List (Fin n),
        IsMaskClique n d adj C →
        (∀ v ∈ C, R.testBit v.val = true) →
        (∀ v ∈ C, acc.testBit v.val = false) →
        C.length ≤ m := by
  intro m cols
  induction cols generalizing m with
  | nil =>
    intro acc R h C _ hcov hnoacc
    simp [checkIndepList] at h
    subst h
    cases C with
    | nil => exact Nat.zero_le m
    | cons x _ =>
      have h1 := hcov x (List.mem_cons_self ..)
      have h2 := hnoacc x (List.mem_cons_self ..)
      rw [h1] at h2; cases h2
  | cons c cs ih =>
    intro acc R h C hcl hcov hnoacc
    cases m with
    | zero => simp [checkIndepList] at h
    | succ m' =>
      unfold checkIndepList at h
      cases hc : checkIndep d adj c with
      | none => rw [hc] at h; cases h
      | some cm =>
        rw [hc] at h
        have hind : IsIndepMask n d adj cm := checkIndep_sound n d adj hsym c cm hc
        have hlen := filter_not_indep_length hind hcl
        have hcl' : IsMaskClique n d adj (C.filter (fun v => !cm.testBit v.val)) :=
          subclique_filter _ hcl
        have hcov' : ∀ v ∈ C.filter (fun v => !cm.testBit v.val), R.testBit v.val = true :=
          fun v hv => hcov v (List.mem_filter.mp hv).1
        have hnoacc' : ∀ v ∈ C.filter (fun v => !cm.testBit v.val), (acc ||| cm).testBit v.val = false := by
          intro v hv
          have hvC : v ∈ C := (List.mem_filter.mp hv).1
          have hvnot : (!cm.testBit v.val) = true := (List.mem_filter.mp hv).2
          have hvcm : cm.testBit v.val = false := by cases hb : cm.testBit v.val <;> simp_all
          rw [Nat.testBit_or, hnoacc v hvC, hvcm]
          rfl
        have hm' : (C.filter (fun v => !cm.testBit v.val)).length ≤ m' :=
          ih m' (acc ||| cm) R h (C.filter (fun v => !cm.testBit v.val)) hcl' hcov' hnoacc'
        omega

/-! ### Removing One Vertex from a Clique (`List.filter (· ≠ u)`) -/

private theorem filter_ne_length_of_mem {α : Type} [DecidableEq α]
    {x : α} {xs : List α} (hnodup : xs.Nodup) (hmem : x ∈ xs) :
    (xs.filter (fun y => decide (y ≠ x))).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    cases hnodup with
    | cons ha_ne hnodup_as =>
      cases hmem with
      | head =>
        have hrest : as.filter (fun y => decide (y ≠ x)) = as := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact decide_eq_true (fun heq => ha_ne y hy heq.symm)
        have hxx : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
        rw [List.filter_cons, hxx, hrest]
        simp
      | tail _ hmem_as =>
        have hax : decide (a ≠ x) = true := decide_eq_true (ha_ne x hmem_as)
        have hstep := ih hnodup_as hmem_as
        rw [List.filter_cons, hax]
        simp only [↓reduceIte, List.length_cons]
        omega

/-! ### Master Soundness Theorem (`checkCert_sound` & `checkBranches_sound`) -/

/-- Split-friendly soundness for a list of `(u, sub)` branches (allows top-level parallel chunks!). -/
theorem checkBranches_sound_step (n d : Nat) (adj : MaskTree)
    (k' : Nat) (subCheck : Nat → CliqueCert → Bool)
    (hsub : ∀ rem sub, subCheck rem sub = true →
      ∀ C : List (Fin n), C.length = k' → IsMaskClique n d adj C →
        (∀ v ∈ C, rem.testBit v.val = true) → False) :
    ∀ branches rem R,
      checkBranches d adj subCheck rem R branches = true →
      ∀ C : List (Fin n), C.length = k' + 1 → IsMaskClique n d adj C →
        (∀ v ∈ C, rem.testBit v.val = true) →
        (∀ v ∈ C, R.testBit v.val = true) := by
  intro branches
  induction branches with
  | nil =>
    intro rem R h C _ _ hrem v hv
    unfold checkBranches at h
    exact testBit_of_subsetMask h (hrem v hv)
  | cons b rest ih =>
    rcases b with ⟨u, sub⟩
    intro rem R h C hlen hcl hrem
    unfold checkBranches at h
    dsimp only at h
    split at h
    · rename_i hcert
      -- Does `C` contain a vertex `x` with `x.val = u`?
      by_cases hex : ∃ x ∈ C, x.val = u
      · rcases hex with ⟨x, hxC, hxu⟩
        exfalso
        have hlen' : (C.filter (fun y => decide (y ≠ x))).length = k' := by
          have := filter_ne_length_of_mem hcl.1 hxC
          omega
        have hcl' : IsMaskClique n d adj (C.filter (fun y => decide (y ≠ x))) := subclique_filter _ hcl
        refine hsub (clearBit rem u &&& adj.get d u) sub hcert (C.filter (fun y => decide (y ≠ x))) hlen' hcl' ?_
        intro w hw
        have hwC : w ∈ C := (List.mem_filter.mp hw).1
        have hwx : w ≠ x := of_decide_eq_true (List.mem_filter.mp hw).2
        have hw_ne_u : w.val ≠ u := fun heq => hwx (Fin.ext (heq.trans hxu.symm))
        rw [Nat.testBit_and, testBit_clearBit, hrem w hwC]
        have hne_b : decide (w.val ≠ u) = true := decide_eq_true hw_ne_u
        have hadj_xw : (adj.get d u).testBit w.val = true := by
          rw [← hxu]
          exact hcl.2 x hxC w hwC hwx.symm
        simp [hne_b, hadj_xw]
      · refine ih (clearBit rem u) R h C hlen hcl ?_
        intro v hv
        rw [testBit_clearBit, hrem v hv]
        have hvu : v.val ≠ u := fun heq => hex ⟨v, hv, heq⟩
        simp [hvu]
    · cases h

/-- **Master `CliqueCert` Soundness Theorem (`checkCert_sound`):**
If `checkCert d adj k S cert = true` for a symmetric `MaskTree`, then NO `k`-clique
exists inside bitmask `S`! -/
theorem checkCert_sound (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val) :
    ∀ k S cert,
      checkCert d adj k S cert = true →
      ∀ C : List (Fin n), C.length = k → IsMaskClique n d adj C →
        (∀ v ∈ C, S.testBit v.val = true) → False := by
  intro k
  induction k with
  | zero =>
    intro _ cert h
    cases cert <;> cases h
  | succ k' ih =>
    intro S cert h C hlen hcl hS
    cases cert with
    | empty =>
      unfold checkCert at h
      have hS0 : S = 0 := eq_of_beq h
      subst hS0
      cases C with
      | nil => simp at hlen
      | cons x _ =>
        have hx := hS x (List.mem_cons_self ..)
        simp at hx
    | cover cols branches =>
      unfold checkCert at h
      cases hcols : checkIndepList d adj k' cols 0 with
      | none => rw [hcols] at h; cases h
      | some R =>
        rw [hcols] at h
        have hcov : ∀ v ∈ C, R.testBit v.val = true :=
          checkBranches_sound_step n d adj k' (checkCert d adj k') ih branches S R h C hlen hcl hS
        have hle : C.length ≤ k' :=
          checkIndepList_sound n d adj hsym k' cols 0 R hcols C hcl hcov (fun _ _ => by simp)
        omega

/-- Split a top-level `(u, sub)` branch chunk without duplicating the final remainder check:
if every `(u, sub) ∈ chunk` passes `checkCert`, then any `(k' + 1)`-clique inside `rem`
must survive clearing all `u ∈ chunk` from `rem`! -/
def checkBranchChunk (d : Nat) (adj : MaskTree) (k' : Nat) (rem : Nat) :
    List (Nat × CliqueCert) → Option Nat
  | [] => some rem
  | (u, sub) :: rest =>
    let rem' := clearBit rem u
    if checkCert d adj k' (rem' &&& adj.get d u) sub then
      checkBranchChunk d adj k' rem' rest
    else none

theorem checkBranchChunk_sound (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val)
    (k' : Nat) :
    ∀ chunk rem remOut,
      checkBranchChunk d adj k' rem chunk = some remOut →
      ∀ C : List (Fin n), C.length = k' + 1 → IsMaskClique n d adj C →
        (∀ v ∈ C, rem.testBit v.val = true) →
        (∀ v ∈ C, remOut.testBit v.val = true) := by
  intro chunk
  induction chunk with
  | nil =>
    intro rem remOut h C _ _ hrem
    simp [checkBranchChunk] at h
    subst h
    exact hrem
  | cons b rest ih =>
    rcases b with ⟨u, sub⟩
    intro rem remOut h C hlen hcl hrem
    unfold checkBranchChunk at h
    dsimp only at h
    split at h
    · rename_i hcert
      by_cases hex : ∃ x ∈ C, x.val = u
      · rcases hex with ⟨x, hxC, hxu⟩
        exfalso
        have hlen' : (C.filter (fun y => decide (y ≠ x))).length = k' := by
          have := filter_ne_length_of_mem hcl.1 hxC
          omega
        have hcl' : IsMaskClique n d adj (C.filter (fun y => decide (y ≠ x))) := subclique_filter _ hcl
        refine checkCert_sound n d adj hsym k' (clearBit rem u &&& adj.get d u) sub hcert (C.filter (fun y => decide (y ≠ x))) hlen' hcl' ?_
        intro w hw
        have hwC : w ∈ C := (List.mem_filter.mp hw).1
        have hwx : w ≠ x := of_decide_eq_true (List.mem_filter.mp hw).2
        have hw_ne_u : w.val ≠ u := fun heq => hwx (Fin.ext (heq.trans hxu.symm))
        rw [Nat.testBit_and, testBit_clearBit, hrem w hwC]
        have hne_b : decide (w.val ≠ u) = true := decide_eq_true hw_ne_u
        have hadj_xw : (adj.get d u).testBit w.val = true := by
          rw [← hxu]
          exact hcl.2 x hxC w hwC hwx.symm
        simp [hne_b, hadj_xw]
      · refine ih (clearBit rem u) remOut h C hlen hcl ?_
        intro v hv
        rw [testBit_clearBit, hrem v hv]
        have hvu : v.val ≠ u := fun heq => hex ⟨v, hv, heq⟩
        simp [hvu]
    · cases h

/-- Close out a top-level cover once chunks have narrowed `rem` to `remFinal ⊆ R`. -/
theorem noMaskClique_of_cover_final (n d : Nat) (adj : MaskTree)
    (hsym : ∀ u v : Fin n, (adj.get d u.val).testBit v.val = (adj.get d v.val).testBit u.val)
    (k' remFinal R : Nat) (cols : List (List Nat))
    (hcols : checkIndepList d adj k' cols 0 = some R)
    (hsub : ((remFinal &&& R) == remFinal) = true)
    (C : List (Fin n)) (hlen : C.length = k' + 1) (hcl : IsMaskClique n d adj C)
    (hrem : ∀ v ∈ C, remFinal.testBit v.val = true) : False := by
  have hcov : ∀ v ∈ C, R.testBit v.val = true := fun v hv => testBit_of_subsetMask hsub (hrem v hv)
  have hle : C.length ≤ k' :=
    checkIndepList_sound n d adj hsym k' cols 0 R hcols C hcl hcov (fun _ _ => by simp)
  omega

end RamseyN134Certs
