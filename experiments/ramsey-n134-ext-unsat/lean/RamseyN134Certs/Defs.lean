import Std.Sat.CNF

/-!
# Formal Ramsey Graph Specification, Bitmask Clique-Free Soundness, and One-Vertex Extension CNF Soundness

Pure Lean 4 (`v4.33.1`, `Init` + `Std` only — zero Mathlib dependency, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`).

Provides:
1. Clean mathematical definitions of finite simple 2-colored complete graphs (`SimpleGraph n`),
   monochromatic cliques (`IsClique`), Ramsey lower-bound witnesses (`IsRamseyWitness n s t G`,
   certifying `R(s, t) > n`), and 1-vertex extensions (`HasOneVertexExtension`).
2. **Exact One-Vertex Extension CNF Soundness Theorem (`no_oneVertexExt_of_cnf_unsat`):**
   Every valid 1-vertex extension of a `(K_s, K_t)`-free graph satisfies every red-`K_{s-1}`
   negative clause and every blue-`K_{t-1}` positive clause of the extension CNF; hence UNSAT
   of `n134_ext.cnf` (certified by `cake_lpr`) mathematically implies zero 1-vertex extensions!
3. **Bitmask Clique-Free Soundness Theorem (`noCliqueFrom_sound`):**
   Soundness of exact `Nat` bitmask branch-and-bound clique elimination (allowing direct
   kernel certification of `HasNoClique` with zero `native_decide`).
-/

namespace RamseyN134Certs

/-- A 2-coloring of the edges of `K_n` (`true` = red, `false` = blue), symmetric and irreflexive. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- A strictly ascending list of `k` vertices in `Fin n` forming a monochromatic clique of color `c`. -/
def IsOrderedClique {n : Nat} (G : SimpleGraph n) (c : Bool) (S : List (Fin n)) : Prop :=
  S.Pairwise (fun u v => u.val < v.val ∧ G.adj u v = c)

/-- General unordered monochromatic clique of distinct vertices. -/
def IsClique {n : Nat} (G : SimpleGraph n) (c : Bool) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = c

/-- `G` has no monochromatic `c`-clique of size `k` (expressed on strictly ordered lists,
equivalent to unordered cliques via sorting). -/
def HasNoOrderedClique {n : Nat} (G : SimpleGraph n) (c : Bool) (k : Nat) : Prop :=
  ∀ S : List (Fin n), S.length = k → ¬ IsOrderedClique G c S

private def insertFin {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if x.val < y.val then x :: y :: ys else y :: insertFin x ys

private theorem insertFin_length {n : Nat} (x : Fin n) (ys : List (Fin n)) :
    (insertFin x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertFin
    split <;> simp [ih]

private theorem mem_insertFin {n : Nat} (x z : Fin n) (ys : List (Fin n)) :
    z ∈ insertFin x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertFin]
  | cons y ys ih =>
    unfold insertFin
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem insertFin_pairwise {n : Nat} (G : SimpleGraph n) (c : Bool) (x : Fin n) (ys : List (Fin n))
    (hnot : x ∉ ys)
    (hall : ∀ y ∈ ys, G.adj x y = c)
    (hp : IsOrderedClique G c ys) :
    IsOrderedClique G c (insertFin x ys) := by
  induction ys with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons y ys ih =>
    unfold insertFin
    have hxy : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    have hall' : ∀ z ∈ ys, G.adj x z = c := fun z hz => hall z (List.mem_cons_of_mem y hz)
    cases hp with
    | cons hy_rel hp_ys =>
      split
      · rename_i hlt
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hy_rel hp_ys)
        intro z hz
        cases hz with
        | head => exact ⟨hlt, hall y (List.mem_cons_self ..)⟩
        | tail _ hz_ys =>
          have hyz := hy_rel z hz_ys
          exact ⟨Nat.lt_trans hlt hyz.1, hall z (List.mem_cons_of_mem y hz_ys)⟩
      · rename_i hge
        have hyx_lt : y.val < x.val := by
          have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
          omega
        refine List.Pairwise.cons ?_ (ih hnot' hall' hp_ys)
        intro z hz
        rw [mem_insertFin] at hz
        rcases hz with rfl | hz_ys
        · exact ⟨hyx_lt, by rw [G.symm]; exact hall y (List.mem_cons_self ..)⟩
        · exact hy_rel z hz_ys

private def sortFin {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertFin x (sortFin xs)

private theorem sortFin_length {n : Nat} (xs : List (Fin n)) : (sortFin xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortFin, insertFin_length, ih]

private theorem mem_sortFin {n : Nat} (z : Fin n) (xs : List (Fin n)) : z ∈ sortFin xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortFin]
  | cons x xs ih => simp [sortFin, mem_insertFin, ih]

private theorem sortFin_orderedClique {n : Nat} (G : SimpleGraph n) (c : Bool) (S : List (Fin n))
    (h : IsClique G c S) : IsOrderedClique G c (sortFin S) := by
  induction S with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases h with ⟨hnodup, hadj⟩
    cases hnodup with
    | cons hx_ne hnodup_xs =>
      have hx_not : x ∉ xs := fun hmem => hx_ne x hmem rfl
      have hsub : IsClique G c xs :=
        ⟨hnodup_xs, fun u hu v hv huv => hadj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) huv⟩
      have hnot' : x ∉ sortFin xs := by rw [mem_sortFin]; exact hx_not
      have hall' : ∀ y ∈ sortFin xs, G.adj x y = c := by
        intro y hy
        rw [mem_sortFin] at hy
        have hne : x ≠ y := hx_ne y hy
        exact hadj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hne
      exact insertFin_pairwise G c x (sortFin xs) hnot' hall' (ih hsub)

/-- Equivalence: excluding strictly ordered `k`-cliques excludes ALL unordered `k`-cliques! -/
theorem noUnorderedClique_of_noOrderedClique {n : Nat} (G : SimpleGraph n) (c : Bool) (k : Nat)
    (h : HasNoOrderedClique G c k) :
    ∀ S : List (Fin n), S.length = k → ¬ IsClique G c S := by
  intro S hlen hcl
  exact h (sortFin S) (by rw [sortFin_length, hlen]) (sortFin_orderedClique G c S hcl)

/-- Formal Ramsey lower-bound witness: `G` on `n` vertices has no red `K_s` and no blue `K_t`
(certifying `R(s, t) > n`). -/
def IsRamseyWitness (n s t : Nat) (G : SimpleGraph n) : Prop :=
  (∀ S : List (Fin n), S.length = s → ¬ IsClique G true S) ∧
  (∀ T : List (Fin n), T.length = t → ¬ IsClique G false T)

/-! ### Exact One-Vertex Extension CNF Soundness Theorem -/

/-- Extend a graph `G` on `n` vertices by one new vertex `n` whose edges to `0 .. n-1` are
given by `x : Fin n → Bool` (`true` = red, `false` = blue). -/
def extendGraph {n : Nat} (G : SimpleGraph n) (x : Fin n → Bool) : SimpleGraph (n + 1) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else x ⟨u.val, hu⟩
    else
      if hv : v.val < n then x ⟨v.val, hv⟩
      else false
  symm u v := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n <;> simp [hu, hv, G.symm]
  loopless u := by
    by_cases hu : u.val < n <;> simp [hu, G.loopless]

/-- `G` admits a valid 1-vertex `(s, t)`-Ramsey extension. -/
def HasOneVertexExtension {n : Nat} (G : SimpleGraph n) (s t : Nat) : Prop :=
  ∃ x : Fin n → Bool, IsRamseyWitness (n + 1) s t (extendGraph G x)

/-- Convert a list of vertices `S` into a SAT clause forcing at least one vertex in `S` to
have polarity `pol` (variables are 1-indexed `v.val + 1`, matching DIMACS `n134_ext.cnf`). -/
def cliqueClause {n : Nat} (pol : Bool) (S : List (Fin n)) : Std.Sat.CNF.Clause Nat :=
  S.map (fun v => (v.val + 1, pol))

private theorem clause_eval_of_mem {a : Nat → Bool} {c : Std.Sat.CNF.Clause Nat}
    {i : Nat} {pol : Bool} (hmem : (i, pol) ∈ c) (hval : a i = pol) :
    Std.Sat.CNF.Clause.eval a c = true := by
  unfold Std.Sat.CNF.Clause.eval
  rw [List.any_eq_true]
  exact ⟨(i, pol), hmem, by simp [hval]⟩

/-- An assignment `assign : Nat → Bool` (induced by `x : Fin n → Bool` at 1-indexed variables)
satisfies the negative red-`K_{s-1}` clause for every red `(s - 1)`-clique `S` of `G`. -/
theorem ext_satisfies_red_clause {n s t : Nat} (G : SimpleGraph n) (x : Fin n → Bool)
    (hext : IsRamseyWitness (n + 1) s t (extendGraph G x))
    (S : List (Fin n)) (hlen : S.length + 1 = s) (hcl : IsClique G true S) :
    Std.Sat.CNF.Clause.eval (fun k => if hk : k - 1 < n then x ⟨k - 1, hk⟩ else false)
      (cliqueClause false S) = true := by
  by_cases hsat : Std.Sat.CNF.Clause.eval
      (fun k => if hk : k - 1 < n then x ⟨k - 1, hk⟩ else false) (cliqueClause false S) = true
  · exact hsat
  · exfalso
    have hall_true : ∀ v ∈ S, x v = true := by
      intro v hv
      by_cases hxv : x v = true
      · exact hxv
      · exfalso
        have hxvf : x v = false := by cases h : x v <;> simp_all
        apply hsat
        apply clause_eval_of_mem (i := v.val + 1) (pol := false)
        · unfold cliqueClause; exact List.mem_map.mpr ⟨v, hv, rfl⟩
        · simp [v.isLt, hxvf]
    let newV : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let S' : List (Fin (n + 1)) := newV :: S.map (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
    have hlen' : S'.length = s := by simp [S', hlen]
    have hcl' : IsClique (extendGraph G x) true S' := by
      refine ⟨?_, ?_⟩
      · refine List.Pairwise.cons ?_ ?_
        · intro u hu heq
          rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
          have : n = v.val := congrArg Fin.val heq
          omega
        · exact List.pairwise_map.mpr (hcl.1.imp (fun {a b} hab (h : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (n + 1)) = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) => hab (Fin.ext (congrArg (Fin.val (n := n + 1)) h))))
      · intro u hu v hv huv
        simp only [S', List.mem_cons, List.mem_map] at hu hv
        rcases hu with rfl | ⟨a, ha, rfl⟩
        · rcases hv with rfl | ⟨b, hb, rfl⟩
          · exact False.elim (huv rfl)
          · simp [extendGraph, newV, b.isLt, hall_true b hb]
        · rcases hv with rfl | ⟨b, hb, rfl⟩
          · simp [extendGraph, newV, a.isLt, hall_true a ha]
          · have hab : a ≠ b := fun h => huv (by subst h; rfl)
            simp [extendGraph, a.isLt, b.isLt, hcl.2 a ha b hb hab]
    exact hext.1 S' hlen' hcl'

/-- Symmetrically, any valid 1-vertex extension satisfies the positive blue-`K_{t-1}` clause
for every blue `(t - 1)`-clique `T` of `G`. -/
theorem ext_satisfies_blue_clause {n s t : Nat} (G : SimpleGraph n) (x : Fin n → Bool)
    (hext : IsRamseyWitness (n + 1) s t (extendGraph G x))
    (T : List (Fin n)) (hlen : T.length + 1 = t) (hcl : IsClique G false T) :
    Std.Sat.CNF.Clause.eval (fun k => if hk : k - 1 < n then x ⟨k - 1, hk⟩ else false)
      (cliqueClause true T) = true := by
  by_cases hsat : Std.Sat.CNF.Clause.eval
      (fun k => if hk : k - 1 < n then x ⟨k - 1, hk⟩ else false) (cliqueClause true T) = true
  · exact hsat
  · exfalso
    have hall_false : ∀ v ∈ T, x v = false := by
      intro v hv
      by_cases hxv : x v = false
      · exact hxv
      · exfalso
        have hxvt : x v = true := by cases h : x v <;> simp_all
        apply hsat
        apply clause_eval_of_mem (i := v.val + 1) (pol := true)
        · unfold cliqueClause; exact List.mem_map.mpr ⟨v, hv, rfl⟩
        · simp [v.isLt, hxvt]
    let newV : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let T' : List (Fin (n + 1)) := newV :: T.map (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
    have hlen' : T'.length = t := by simp [T', hlen]
    have hcl' : IsClique (extendGraph G x) false T' := by
      refine ⟨?_, ?_⟩
      · refine List.Pairwise.cons ?_ ?_
        · intro u hu heq
          rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
          have : n = v.val := congrArg Fin.val heq
          omega
        · exact List.pairwise_map.mpr (hcl.1.imp (fun {a b} hab (h : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (n + 1)) = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) => hab (Fin.ext (congrArg (Fin.val (n := n + 1)) h))))
      · intro u hu v hv huv
        simp only [T', List.mem_cons, List.mem_map] at hu hv
        rcases hu with rfl | ⟨a, ha, rfl⟩
        · rcases hv with rfl | ⟨b, hb, rfl⟩
          · exact False.elim (huv rfl)
          · simp [extendGraph, newV, b.isLt, hall_false b hb]
        · rcases hv with rfl | ⟨b, hb, rfl⟩
          · simp [extendGraph, newV, a.isLt, hall_false a ha]
          · have hab : a ≠ b := fun h => huv (by subst h; rfl)
            simp [extendGraph, a.isLt, b.isLt, hcl.2 a ha b hb hab]
    exact hext.2 T' hlen' hcl'

/-- **Master One-Vertex Extension CNF Soundness Theorem (`no_oneVertexExt_of_cnf_unsat`):**
Given any CNF `F : Std.Sat.CNF Nat` whose clauses are all red `K_{s-1}` negative clauses or
blue `K_{t-1}` positive clauses of `G`, if `F.Unsat` (e.g. certified by `cake_lpr` on
`n134_ext.cnf` / `n134_ext.lrat`), then `G` has NO 1-vertex `(s, t)`-Ramsey extension! -/
theorem no_oneVertexExt_of_cnf_unsat {n s t : Nat} (G : SimpleGraph n) (F : Std.Sat.CNF Nat)
    (hclauses : ∀ cl ∈ F.clauses,
      (∃ S : List (Fin n), S.length + 1 = s ∧ IsClique G true S ∧ cl = cliqueClause false S) ∨
      (∃ T : List (Fin n), T.length + 1 = t ∧ IsClique G false T ∧ cl = cliqueClause true T))
    (hunsat : F.Unsat) :
    ¬ HasOneVertexExtension G s t := by
  intro ⟨x, hext⟩
  let assign : Nat → Bool := fun k => if hk : k - 1 < n then x ⟨k - 1, hk⟩ else false
  have hsat : F.eval assign = true := by
    unfold Std.Sat.CNF.eval
    rw [Array.all_eq_true]
    intro i hi
    have hmem : F.clauses[i] ∈ F.clauses := Array.getElem_mem hi
    rcases hclauses F.clauses[i] hmem with ⟨S, hlen, hclS, heq⟩ | ⟨T, hlen, hclT, heq⟩
    · rw [heq]; exact ext_satisfies_red_clause G x hext S hlen hclS
    · rw [heq]; exact ext_satisfies_blue_clause G x hext T hlen hclT
  have hf := hunsat assign
  rw [hsat] at hf
  cases hf

/-! ### Bitmask Representation & Kernel Clique-Free Verifier (Zero `native_decide`) -/

/-- Complete binary tree of depth `d` storing `Nat` bitmasks for `O(log n)` kernel lookup. -/
inductive MaskTree where
  | leaf (val : Nat) : MaskTree
  | node (lo hi : MaskTree) : MaskTree

def MaskTree.get (d : Nat) (t : MaskTree) (idx : Nat) : Nat :=
  match d, t with
  | 0, .leaf v => v
  | d' + 1, .node l r =>
    let half := 2 ^ d'
    if idx < half then l.get d' idx else r.get d' (idx - half)
  | _, _ => 0

/-- Bitmask graph predicate: bit `v` of `masks.get d u` represents `adj u v`. -/
def bitAdj (d : Nat) (masks : MaskTree) (u v : Nat) : Bool :=
  (masks.get d u).testBit v

/-- Check bitmask symmetry and looplessness across all pairs `u, v < n`. -/
def checkGraphMasks (n d : Nat) (masks : MaskTree) : Bool :=
  let rec goRow (u : Nat) : Bool :=
    match u with
    | 0 => true
    | u' + 1 =>
      let m := masks.get d u'
      if m.testBit u' then false
      else
        let rec goCol (v : Nat) : Bool :=
          match v with
          | 0 => true
          | v' + 1 =>
            if m.testBit v' == (masks.get d v').testBit u' then goCol v' else false
        if goCol u' then goRow u' else false
  goRow n

private theorem checkGraphMasks_goCol_sound (d : Nat) (masks : MaskTree) (u : Nat) :
    ∀ k, checkGraphMasks.goRow.goCol d masks u (masks.get d u) k = true →
      ∀ v, v < k → (masks.get d u).testBit v = (masks.get d v).testBit u := by
  intro k
  induction k with
  | zero => intro _ v hv; omega
  | succ v' ih =>
    unfold checkGraphMasks.goRow.goCol
    intro h v hv
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      by_cases hvv : v = v'
      · subst hvv; exact heq
      · exact ih h v (by omega)
    · cases h

private theorem checkGraphMasks_goRow_sound (d : Nat) (masks : MaskTree) :
    ∀ k, checkGraphMasks.goRow d masks k = true →
      (∀ u, u < k → (masks.get d u).testBit u = false) ∧
      (∀ u v, u < k → v < u → (masks.get d u).testBit v = (masks.get d v).testBit u) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ h => by omega, fun _ _ h => by omega⟩
  | succ u' ih =>
    unfold checkGraphMasks.goRow
    dsimp only
    intro h
    split at h
    · cases h
    · rename_i hloop
      have hloop_f : (masks.get d u').testBit u' = false := by
        cases hb : (masks.get d u').testBit u' <;> simp_all
      split at h
      · rename_i hcol
        have hprev := ih h
        have hsym := checkGraphMasks_goCol_sound d masks u' u' hcol
        refine ⟨fun u hu => ?_, fun u v hu hvu => ?_⟩
        · by_cases hu' : u = u'
          · subst hu'; exact hloop_f
          · exact hprev.1 u (by omega)
        · by_cases hu' : u = u'
          · subst hu'; exact hsym v hvu
          · exact hprev.2 u v (by omega) hvu
      · cases h

/-- Construct a `SimpleGraph n` directly from a verified `MaskTree`. -/
def graphOfMasks (n d : Nat) (masks : MaskTree) (h : checkGraphMasks n d masks = true) : SimpleGraph n where
  adj u v := bitAdj d masks u.val v.val
  symm u v := by
    have hall := checkGraphMasks_goRow_sound d masks n h
    unfold bitAdj
    by_cases hlt : v.val < u.val
    · exact hall.2 u.val v.val u.isLt hlt
    · by_cases heq : u.val = v.val
      · rw [heq]
      · exact (hall.2 v.val u.val v.isLt (by omega)).symm
  loopless u := by
    have hall := checkGraphMasks_goRow_sound d masks n h
    exact hall.1 u.val u.isLt

/-- Logarithmic-depth count of set bits of `m` in `[lo, lo + 2 ^ b)` strictly below `u`. -/
def popBelowPow2 (u m : Nat) : Nat → Nat → Nat
  | 0, v => if v < u && m.testBit v then 1 else 0
  | b + 1, v =>
    if v >= u then 0
    else popBelowPow2 u m b v + popBelowPow2 u m b (v + 2 ^ b)

/-- Logarithmic-depth exact count of red edges `{v < u < n | adj u v = true}` over `[lo, lo + 2 ^ b)`. -/
def countRedEdgesPow2 (n d : Nat) (masks : MaskTree) : Nat → Nat → Nat
  | 0, u => if u < n then popBelowPow2 u (masks.get d u) d 0 else 0
  | b + 1, lo =>
    if lo >= n then 0
    else countRedEdgesPow2 n d masks b lo + countRedEdgesPow2 n d masks b (lo + 2 ^ b)

/-- Exact bitmask count of red edges `{v < u < n | adj u v = true}` (depth `d` where `n ≤ 2 ^ d`). -/
def countRedEdges (n d : Nat) (masks : MaskTree) : Nat :=
  countRedEdgesPow2 n d masks d 0

/-- Divide-and-conquer bitmask scanner over `[v, v + 2 ^ b)` skipping empty bit-blocks in `O(1)`.
Stack depth is at most `b ≤ 8`! -/
def scanPow2 (n d : Nat) (adjMasks : MaskTree) (subCheck : Nat → Nat → Bool) :
    Nat → Nat → Nat → Bool
  | 0, v, cMask =>
    if v < n && cMask.testBit v then
      let hiMask := ((1 <<< n) - 1) ^^^ ((1 <<< (v + 1)) - 1)
      subCheck (v + 1) (cMask &&& adjMasks.get d v &&& hiMask)
    else true
  | b + 1, v, cMask =>
    if v >= n || cMask == 0 then true
    else
      let span := (cMask >>> v) &&& ((1 <<< (2 ^ (b + 1))) - 1)
      if span == 0 then true
      else
        scanPow2 n d adjMasks subCheck b v cMask &&
        scanPow2 n d adjMasks subCheck b (v + 2 ^ b) cMask

/-- Exact divide-and-conquer bitmask clique-free checker (structurally recursive on `k`, stack depth `≤ 8*k`). -/
def noCliqueFrom (n d : Nat) (adjMasks : MaskTree) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | 1, _, cand => cand == 0
  | k + 2, v, cand =>
    if cand == 0 || v >= n then true
    else scanPow2 n d adjMasks (noCliqueFrom n d adjMasks (k + 1)) d 0 cand

private theorem testBit_hiMask (n v w : Nat) (hw1 : v + 1 ≤ w) (hw2 : w < n) :
    (((1 <<< n) - 1) ^^^ ((1 <<< (v + 1)) - 1)).testBit w = true := by
  have h1 : (1 <<< n) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  have h2 : (1 <<< (v + 1)) = 2 ^ (v + 1) := by simp [Nat.shiftLeft_eq]
  rw [h1, h2, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have ha : decide (w < n) = true := decide_eq_true hw2
  have hb : decide (w < v + 1) = false := decide_eq_false (by omega)
  simp [ha, hb]

private theorem testBit_span_true (cMask v b u : Nat)
    (h1 : v ≤ u) (h2 : u < v + 2 ^ b) (hbit : cMask.testBit u = true) :
    ((cMask >>> v) &&& ((1 <<< (2 ^ b)) - 1)).testBit (u - v) = true := by
  have hsh : (1 <<< (2 ^ b)) = 2 ^ (2 ^ b) := by simp [Nat.shiftLeft_eq]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hsh, Nat.testBit_two_pow_sub_one]
  have hadd : v + (u - v) = u := by omega
  have hlt : decide (u - v < 2 ^ b) = true := decide_eq_true (by omega)
  rw [hadd, hbit, hlt]
  rfl

private theorem scanPow2_sound (n d : Nat) (adjMasks : MaskTree) (subCheck : Nat → Nat → Bool)
    (u : Fin n) (rest : List (Fin n))
    (hsub : ∀ vNext nextMask, subCheck vNext nextMask = true →
      (∀ w ∈ rest, vNext ≤ w.val ∧ nextMask.testBit w.val = true) →
      rest.Pairwise (fun a b => a.val < b.val ∧ (adjMasks.get d a.val).testBit b.val = true) →
      False)
    (hu_rest : ∀ w ∈ rest, u.val < w.val ∧ (adjMasks.get d u.val).testBit w.val = true)
    (hpair_rest : rest.Pairwise (fun a b => a.val < b.val ∧ (adjMasks.get d a.val).testBit b.val = true)) :
    ∀ b v cMask,
      v ≤ u.val →
      u.val < v + 2 ^ b →
      cMask.testBit u.val = true →
      (∀ w ∈ rest, cMask.testBit w.val = true) →
      scanPow2 n d adjMasks subCheck b v cMask = true →
      False := by
  intro b
  induction b with
  | zero =>
    intro v cMask hv1 hv2 hu_c hrest_c hs
    have huv : v = u.val := by omega
    subst huv
    unfold scanPow2 at hs
    have hcond : (decide (u.val < n) && cMask.testBit u.val) = true := by
      simp [u.isLt, hu_c]
    rw [hcond] at hs
    simp only [↓reduceIte] at hs
    refine hsub (u.val + 1) _ hs ?_ hpair_rest
    intro w hw
    have huw := hu_rest w hw
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_and, hrest_c w hw, huw.2,
        testBit_hiMask n u.val w.val (by omega) w.isLt]
    rfl
  | succ b' ih =>
    intro v cMask hv1 hv2 hu_c hrest_c hs
    unfold scanPow2 at hs
    dsimp only at hs
    have hvlt : ¬ (v ≥ n) := Nat.not_le.mpr (Nat.lt_of_le_of_lt hv1 u.isLt)
    have hc0 : (cMask == 0) = false := by
      by_cases hc : cMask = 0
      · subst hc; simp at hu_c
      · simp [hc]
    have hor : (decide (v ≥ n) || (cMask == 0)) = false := by
      simp [hvlt, hc0]
    rw [hor] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have hspan_ne : (((cMask >>> v) &&& ((1 <<< (2 ^ (b' + 1))) - 1)) == 0) = false := by
      by_cases hsp : ((cMask >>> v) &&& ((1 <<< (2 ^ (b' + 1))) - 1)) = 0
      · have hb := testBit_span_true cMask v (b' + 1) u.val hv1 hv2 hu_c
        rw [hsp] at hb
        simp at hb
      · simp [hsp]
    rw [hspan_ne] at hs
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hs
    have hpow : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ]; omega
    by_cases hmid : u.val < v + 2 ^ b'
    · exact ih v cMask hv1 hmid hu_c hrest_c hs.1
    · exact ih (v + 2 ^ b') cMask (by omega) (by omega) hu_c hrest_c hs.2

/-- Soundness of the divide-and-conquer bitmask clique-free checker (`noCliqueFrom_sound`):
If `noCliqueFrom n d adjMasks k vStart cand = true` (with `n ≤ 2 ^ d`), then NO strictly ascending
`k`-list of vertices `≥ vStart` all present in `cand` forms a pairwise `adjMasks`-adjacent clique! -/
theorem noCliqueFrom_sound (n d : Nat) (adjMasks : MaskTree) (hnd : n ≤ 2 ^ d) :
    ∀ k vStart cand, noCliqueFrom n d adjMasks k vStart cand = true →
      ∀ S : List (Fin n), S.length = k →
        (∀ u ∈ S, vStart ≤ u.val ∧ cand.testBit u.val = true) →
        S.Pairwise (fun u v => u.val < v.val ∧ (adjMasks.get d u.val).testBit v.val = true) →
        False := by
  intro k
  induction k with
  | zero =>
    intro vStart cand h
    cases h
  | succ k' ih =>
    cases k' with
    | zero =>
      intro vStart cand h S hlen hmem _
      unfold noCliqueFrom at h
      simp only [beq_iff_eq] at h
      subst h
      cases S with
      | nil => simp at hlen
      | cons u _ =>
        have hu := (hmem u (List.mem_cons_self ..)).2
        simp at hu
    | succ k'' =>
      intro vStart cand h S hlen hmem hpair
      cases S with
      | nil => simp at hlen
      | cons u rest =>
        unfold noCliqueFrom at h
        have hu_mem := hmem u (List.mem_cons_self ..)
        have hcand_ne : (cand == 0) = false := by
          by_cases hc : cand = 0
          · subst hc; simp at hu_mem
          · simp [hc]
        have hv_lt : ¬ (vStart ≥ n) := Nat.not_le.mpr (Nat.lt_of_le_of_lt hu_mem.1 u.isLt)
        have hor : ((cand == 0) || decide (vStart ≥ n)) = false := by simp [hcand_ne, hv_lt]
        rw [hor] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hpair with
        | cons hu_rest hpair_rest =>
          have hlen_rest : rest.length = k'' + 1 := by simp at hlen; omega
          exact scanPow2_sound n d adjMasks (noCliqueFrom n d adjMasks (k'' + 1)) u rest
            (fun vNext nextMask hrec hr_mem hr_pair => ih vNext nextMask hrec rest hlen_rest hr_mem hr_pair)
            hu_rest hpair_rest d 0 cand (Nat.zero_le _)
            (by have := u.isLt; omega) hu_mem.2
            (fun w hw => (hmem w (List.mem_cons_of_mem u hw)).2) h

/-- Check that every single vertex `v ∈ [vLo, vLo + len)` cannot start a `k`-clique in `adjMasks`,
so large graphs (`n = 134`) can split their clique-free proof across independent per-range lemmas! -/
def noCliqueRange (n d : Nat) (adjMasks : MaskTree) (k vLo len : Nat) : Bool :=
  let rec go (rem v : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let hiMask := ((1 <<< n) - 1) ^^^ ((1 <<< (v + 1)) - 1)
      let nextMask := (adjMasks.get d v) &&& hiMask
      if noCliqueFrom n d adjMasks (k - 1) (v + 1) nextMask then go r (v + 1) else false
  go len vLo

private theorem noCliqueRange_go_sound (n d : Nat) (adjMasks : MaskTree) (hnd : n ≤ 2 ^ d)
    (k : Nat) (hk : 2 ≤ k) :
    ∀ rem vLo, noCliqueRange.go n d adjMasks k rem vLo = true →
      ∀ (u : Fin n) (rest : List (Fin n)), (u :: rest).length = k →
        vLo ≤ u.val → u.val < vLo + rem →
        (u :: rest).Pairwise (fun a b => a.val < b.val ∧ (adjMasks.get d a.val).testBit b.val = true) →
        False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1 h2 _; omega
  | succ r ih =>
    intro vLo h u rest hlen h1 h2 hpair
    unfold noCliqueRange.go at h
    dsimp only at h
    split at h
    · rename_i hcheck
      by_cases huv : u.val = vLo
      · subst huv
        cases hpair with
        | cons hu_rest hpair_rest =>
          refine noCliqueFrom_sound n d adjMasks hnd (k - 1) (u.val + 1)
            (adjMasks.get d u.val &&& (((1 <<< n) - 1) ^^^ ((1 <<< (u.val + 1)) - 1)))
            hcheck rest (by simp at hlen; omega) ?_ hpair_rest
          intro w hw
          have huw := hu_rest w hw
          refine ⟨by omega, ?_⟩
          rw [Nat.testBit_and, huw.2, testBit_hiMask n u.val w.val (by omega) w.isLt]
          rfl
      · exact ih (vLo + 1) h u rest hlen (by omega) (by omega) hpair
    · cases h

/-- Per-range soundness lemma for splitting `HasNoOrderedClique` across vertex intervals `[vLo, vLo + len)`. -/
theorem noOrderedClique_range_sound (n d : Nat) (adjMasks : MaskTree) (hnd : n ≤ 2 ^ d)
    (k vLo len : Nat) (hk : 2 ≤ k)
    (h : noCliqueRange n d adjMasks k vLo len = true)
    (u : Fin n) (rest : List (Fin n)) (hlen : (u :: rest).length = k)
    (h1 : vLo ≤ u.val) (h2 : u.val < vLo + len)
    (hpair : (u :: rest).Pairwise (fun a b => a.val < b.val ∧ (adjMasks.get d a.val).testBit b.val = true)) :
    False :=
  noCliqueRange_go_sound n d adjMasks hnd k hk len vLo h u rest hlen h1 h2 hpair

/-- Verify that `blueMasks` is the exact irreflexive complement of `redMasks` on `0 .. n-1`:
for every `u < n`, `blueMasks[u] = ((1 <<< n) - 1) ^^^ redMasks[u] ^^^ (1 <<< u)`. -/
def checkBlueComplement (n d : Nat) (redMasks blueMasks : MaskTree) : Bool :=
  let allMask := (1 <<< n) - 1
  let rec go (u : Nat) : Bool :=
    match u with
    | 0 => true
    | u' + 1 =>
      if blueMasks.get d u' == (allMask ^^^ redMasks.get d u' ^^^ (1 <<< u')) then go u' else false
  go n

private theorem checkBlueComplement_go_sound (d : Nat) (redMasks blueMasks : MaskTree) (allMask : Nat) :
    ∀ k, checkBlueComplement.go d redMasks blueMasks allMask k = true →
      ∀ u, u < k →
        blueMasks.get d u = (allMask ^^^ redMasks.get d u ^^^ (1 <<< u)) := by
  intro k
  induction k with
  | zero => intro _ u hu; omega
  | succ u' ih =>
    unfold checkBlueComplement.go
    intro h u hu
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      by_cases hu' : u = u'
      · subst hu'; exact heq
      · exact ih h u (by omega)
    · cases h

private theorem testBit_xor_one_shl (a v i : Nat) (hne : i ≠ v) :
    (a ^^^ (1 <<< v)).testBit i = a.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hle : v ≤ i
  · have h1 : (1 : Nat).testBit (i - v) = false := by
      cases hd : i - v with
      | zero => omega
      | succ m => rw [Nat.testBit_succ]; simp
    simp [hle, h1]
  · simp [hle]

theorem blueMask_testBit_of_complement (n d : Nat) (redMasks blueMasks : MaskTree)
    (hcomp : checkBlueComplement n d redMasks blueMasks = true)
    (u v : Fin n) (hne : u.val ≠ v.val) :
    (blueMasks.get d u.val).testBit v.val = !(redMasks.get d u.val).testBit v.val := by
  have heq := checkBlueComplement_go_sound d redMasks blueMasks ((1 <<< n) - 1) n hcomp u.val u.isLt
  rw [heq, testBit_xor_one_shl _ u.val v.val (by omega)]
  have h1 : (1 <<< n) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [Nat.testBit_xor, h1, Nat.testBit_two_pow_sub_one]
  have hv : decide (v.val < n) = true := decide_eq_true v.isLt
  rw [hv]
  cases (redMasks.get d u.val).testBit v.val <;> rfl

end RamseyN134Certs
