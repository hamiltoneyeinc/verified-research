import SATReductions.TwoZeroP2Refine

noncomputable section
open Finset
open scoped Classical
namespace SATReductions
open TwoZeroP2

variable {G : Fin 34 → Fin 34 → Prop} {u a b x : Fin 34}

namespace Global6P2

def left (i : Fin 6) : Fin 12 := ⟨2*i.val, by omega⟩
def right (i : Fin 6) : Fin 12 := ⟨2*i.val+1, by omega⟩

private theorem front {v : Fin 4 → Fin 34} {n : Fin 20}
    (h : rowMult G u v = histogram n) (last : n = 18 ∨ n = 19)
    (hx : x ∈ B G u) : ¬(G (v 0) x ∧ G (v 1) x) ∧ ¬(G (v 2) x ∧ G (v 3) x) := by
  have pos : 0 < rowMult G u v (incidence G v x) :=
    Int.ofNat_lt.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  rw [h] at pos
  have support : ∀ p, 0 < histogram 18 p ∨ 0 < histogram 19 p →
      ¬(p 0 = true ∧ p 1 = true) ∧ ¬(p 2 = true ∧ p 3 = true) := by decide
  simpa [incidence] using support (incidence G v x) (by
    rcases last with rfl|rfl
    · exact .inl pos
    · exact .inr pos)

end Global6P2

open Global6P2

theorem b315_d12_6P2_local {w : Fin 12 → Fin 34}
    (inj : Function.Injective w) (img : H G u = univ.image w)
    (adj : ∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j)
    {n : Fin 20} (hist : rowMult G u ![w 0, w 1, w 2, w 3] = histogram n)
    (last : n = 18 ∨ n = 19)
    (tail : ∀ k : Fin 4, ∀ x ∈ B G u,
      ¬(G (w (otherLeft k)) x ∧ G (w (otherRight k)) x)) :
    (∀ i : Fin 6, ov G u (w (left i)) (w (right i)) = 0) ∧
    (∀ a, G u a → c G u a = 1) := by
  constructor
  · intro i
    unfold ov localC
    apply sum_eq_zero
    intro x hx
    have sep : ¬(G (w (left i)) x ∧ G (w (right i)) x) := by
      have cover : ∀ j, j = 0 ∨ j = 1 ∨
          ∃ k, left j = otherLeft k ∧ right j = otherRight k := by decide
      rcases cover i with rfl|rfl|⟨k,l,r⟩
      · exact (front hist last hx).1
      · exact (front hist last hx).2
      · rw [l,r]; exact tail k x hx
    by_cases h : G (w (left i)) x
    · rw [zero (show ¬G (w (right i)) x from fun e => sep ⟨h,e⟩), mul_zero]
    · rw [zero h, zero_mul]
  · intro a ha
    have mem := memH.mpr ha
    rw [img] at mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    have mates : ∀ i : Fin 12, ∃ k, ∀ j, TableEdge table_d12_6P2 i j ↔ j = k := by
      unfold TableEdge
      decide
    obtain ⟨k,hk⟩ := mates i
    rw [← common, img, sum_image inj.injOn]
    simp [A,adj,hk]

namespace Global6P2

private def miss (G : Fin 34 → Fin 34 → Prop) (a b y : Fin 34) :=
  1 - A G a y - A G b y

private structure Block (G : Fin 34 → Fin 34 → Prop) (u a b : Fin 34) : Prop where
  ha : G u a
  hb : G u b
  edge : G a b
  sep : ∀ y ∈ B G u, ¬(G a y ∧ G b y)

private structure Frame (G : Fin 34 → Fin 34 → Prop) (u : Fin 34)
    (l r : Fin 6 → Fin 34) : Prop where
  root : deg G u = 12
  unique : ∀ a, G u a → c G u a = 1
  block : ∀ i, Block G u (l i) (r i)
  cross : ∀ i j, i ≠ j → BluePair G (l i) (l j) ∧ BluePair G (l i) (r j) ∧
    BluePair G (r i) (l j) ∧ BluePair G (r i) (r j)
  split : ∀ f : Fin 34 → ℤ, ∑ a ∈ H G u, f a = ∑ i, (f (l i) + f (r i))

private theorem frame {w : Fin 12 → Fin 34} (du : deg G u = 12)
    (inj : Function.Injective w) (img : H G u = univ.image w)
    (adj : ∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j)
    (loc : (∀ i : Fin 6, ov G u (w (left i)) (w (right i)) = 0) ∧
      (∀ a, G u a → c G u a = 1)) : Frame G u (w ∘ left) (w ∘ right) := by
  have mem (i) : G u (w i) := memH.mp (by rw [img]; exact mem_image_of_mem w (mem_univ i))
  refine ⟨du,loc.2,fun i => ⟨mem _,mem _,?_,?_⟩,?_,?_⟩
  · exact (adj _ _).mpr ((show ∀ j, TableEdge table_d12_6P2 (left j) (right j) by
      unfold TableEdge; decide) i)
  · rintro y hy ⟨p,q⟩
    exact (by decide : ¬ (1 : ℤ) ≤ 0) ((hit hy p q).trans_eq (loc.1 i))
  · have blue {i j} (h : i ≠ j ∧ ¬TableEdge table_d12_6P2 i j) :
        BluePair G (w i) (w j) := ⟨inj.ne h.1,mt (adj _ _).mp h.2⟩
    intro i j h
    have off : ∀ i j, i ≠ j →
        (left i ≠ left j ∧ ¬TableEdge table_d12_6P2 (left i) (left j)) ∧
        (left i ≠ right j ∧ ¬TableEdge table_d12_6P2 (left i) (right j)) ∧
        (right i ≠ left j ∧ ¬TableEdge table_d12_6P2 (right i) (left j)) ∧
        (right i ≠ right j ∧ ¬TableEdge table_d12_6P2 (right i) (right j)) := by
      unfold TableEdge; decide
    obtain ⟨a,b,c,d⟩ := off i j h
    exact ⟨blue a,blue b,blue c,blue d⟩
  · intro f
    rw [img, sum_image inj.injOn]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, add_assoc]
    rfl

variable {l r : Fin 6 → Fin 34}

private theorem Block.nonneg (p : Block G u a b) (y) (hy : y ∈ B G u) :
    0 ≤ miss G a b y := by
  unfold miss
  by_cases e : G a y
  · rw [one e, zero (show ¬G b y from fun f => p.sep y hy ⟨e,f⟩)]; decide
  · rw [zero e]; have := bit G b y; omega

private theorem Frame.column (f : Frame G u l r) (g : BookFree 34 3 15 G)
    {a} (ha : G u a) : ext G u a = 10 - t G 12 a := by
  rw [extCount g ha,f.unique a ha,t]
  omega

private def cost (G : Fin 34 → Fin 34 → Prop) (a b : Fin 34) := t G 12 a + t G 12 b

-- Multiplying the two missing indicators counts the intersection of the missing sets.
private theorem Frame.pair (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (i j : Fin 6) (ne : i ≠ j) :
    cost G (l i) (r i) + cost G (l j) (r j) +
      (∑ y ∈ B G u, miss G (l i) (r i) y * miss G (l j) (r j) y) ≤ 1 := by
  have bound {a b} (ha : G u a) (hb : G u b) (p : BluePair G a b) :
      ov G u a b ≤ 5 - t G 12 a - t G 12 b := by
    have := ovBlue g ha hb p
    have := lcPos G (H G u) a b
    unfold t
    omega
  obtain ⟨ll,lr,rl,rr⟩ := f.cross i j ne
  have p := f.block i
  have q := f.block j
  have h₁ := bound p.ha q.ha ll
  have h₂ := bound p.ha q.hb lr
  have h₃ := bound p.hb q.ha rl
  have h₄ := bound p.hb q.hb rr
  have c₁ := f.column g p.ha
  have c₂ := f.column g p.hb
  have c₃ := f.column g q.ha
  have c₄ := f.column g q.hb
  unfold ext at c₁ c₂ c₃ c₄
  unfold ov localC at h₁ h₂ h₃ h₄
  simp only [cost,miss,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,
    sum_const,nsmul_eq_mul,sizeB g,f.root]
  omega

private theorem Frame.small (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (hm : AtMost G 12) : S G 12 u ≤ 1 := by
  let s := fun i => cost G (l i) (r i)
  have nn (i) : 0 ≤ s i := add_nonneg (tpos hm _) (tpos hm _)
  have two (i j) (ne : i ≠ j) : s i + s j ≤ 1 :=
    (le_add_of_nonneg_right (sum_nonneg fun y hy =>
      mul_nonneg ((f.block i).nonneg y hy) ((f.block j).nonneg y hy))).trans (f.pair g i j ne)
  rw [S,f.split]
  change ∑ i, s i ≤ 1
  by_cases h : ∀ i, s i = 0
  · simp [h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have pos := nn i
  rw [sum_eq_single i (fun j _ hj => by have := two j i hj; have := nn j; omega)
    (fun h => (h (mem_univ i)).elim)]
  obtain ⟨j,hj⟩ := (show ∀ i : Fin 6, ∃ j, j ≠ i by decide) i
  have := two j i hj
  have := nn j
  omega

private theorem Frame.rows (f : Frame G u l r) (g : BookFree 34 3 15 G) :
    ∑ y ∈ B G u, (6 - c G u y) = 6 + S G 12 u := by
  have e : ∑ y ∈ B G u, c G u y = ∑ a ∈ H G u, (10 - t G 12 a) := by
    simp_rw [← common]
    rw [sum_comm]
    exact sum_congr rfl fun a ha => by
      rw [← f.column g (memH.mp ha)]
      exact sum_congr rfl fun y _ => flipA g y a
  rw [sum_sub_distrib,e,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,sizeB g,sizeH,f.root]
  unfold S
  omega

private theorem Frame.blue (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (hx : x ∈ B G u) : t G 12 x ≤ 6 - c G u x := by
  obtain ⟨d,h⟩ := memB.mp hx
  have := cap g d h
  rw [f.root] at this
  unfold t
  omega

private def Unique (G : Fin 34 → Fin 34 → Prop) :=
  ∀ v, deg G v = 12 → ∀ a, G v a → c G v a = 1

private theorem Frame.missing (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (full : ∀ a, G u a → deg G a = 12) (p : Block G u a b) :
    ∑ y ∈ B G u, miss G a b y = 1 := by
  have ea := f.column g p.ha
  have eb := f.column g p.hb
  unfold ext t at ea eb
  rw [full _ p.ha] at ea
  rw [full _ p.hb] at eb
  simp only [miss,sum_sub_distrib,sum_const,nsmul_eq_mul,sizeB g,f.root]
  omega

-- For a hit on a, the mate b already shares a with x inside H.
private theorem outside (g : BookFree 34 3 15 G) (uniq : Unique G)
    (full : ∀ a, G u a → deg G a = 12) (hx : x ∈ B G u)
    (ha : G u a) (hb : G u b) (ab : G a b) (ax : G a x) (bx : ¬G b x) :
    ov G u a x + ov G u b x ≤ deg G x - 6 := by
  have split (v) : c G v x = localC G (H G u) v x + ov G u v x := by
    unfold c localC ov
    rw [splitSum g u, zero (show ¬G x u from fun e => (memB.mp hx).2 (g.sym e)),
      mul_zero,zero_add]
    rfl
  have h₁ := split a
  have h₂ := split b
  have h₃ := uniq a (full a ha) x ax
  have h₄ := lcPos G (H G u) a x
  have h₅ := hit (memH.mpr ha) (g.sym ab) (g.sym ax)
  have h₆ := cap g (show b ≠ x from fun e => (memB.mp hx).2 (e ▸ hb)) bx
  rw [full b hb] at h₆
  omega

-- The unhit part of the missing set has size at most c(u,x) - 5.
private theorem Frame.hitBound (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (uniq : Unique G) (full : ∀ a, G u a → deg G a = 12)
    (hx : x ∈ B G u) (p : Block G u a b) (e : G a x ∨ G b x) :
    5 ≤ c G u x ∧ (c G u x = 5 → ∀ y ∈ B G u, miss G a b y = 1 → G x y) := by
  have bound : ov G u a x + ov G u b x ≤ deg G x - 6 := by
    rcases e with h|h
    · exact outside g uniq full hx p.ha p.hb p.edge h (fun k => p.sep x hx ⟨h,k⟩)
    · rw [add_comm]
      exact outside g uniq full hx p.hb p.ha (g.sym p.edge) h (fun k => p.sep x hx ⟨k,h⟩)
  have row : deg G x = c G u x + ext G u x := by
    have d := splitSum g u (A G x)
    rw [zero (show ¬G x u from fun e => (memB.mp hx).2 (g.sym e)),zero_add,common] at d
    exact d
  let m := fun y => miss G a b y * (1 - A G x y)
  have nn (y) (hy : y ∈ B G u) : 0 ≤ m y :=
    mul_nonneg (p.nonneg y hy) (by have := bit G x y; omega)
  have le : ∑ y ∈ B G u, m y ≤ c G u x - 5 := by
    simp only [m,mul_sub,mul_one,sum_sub_distrib,f.missing g full p]
    simp only [miss,sub_mul,one_mul,sum_sub_distrib]
    unfold ov localC at bound
    unfold ext at row
    omega
  refine ⟨by have := sum_nonneg nn; omega, ?_⟩
  intro eq y hy my
  by_contra n
  have h := (single nn hy).trans le
  simp [m,my,zero n,eq] at h

private theorem Frame.hits (f : Frame G u l r) (g : BookFree 34 3 15 G) (x) :
    c G u x = ∑ i, (A G (l i) x + A G (r i) x) := by
  rw [← common, f.split]
  exact sum_congr rfl fun _ _ => congrArg₂ (· + ·) (flipA g _ _) (flipA g _ _)

private theorem Frame.noClique (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (uniq : Unique G) (full : ∀ a, G u a → deg G a = 12)
    (hm : AtMost G 12) (zeroS : S G 12 u = 0)
    (nonempty : ∀ x ∈ B G u, c G u x ≠ 0) : False := by
  let D := (B G u).filter fun y => c G u y = 5
  have lo (x) (hx : x ∈ B G u) : 5 ≤ c G u x := by
    by_cases h : ∃ i, G (l i) x ∨ G (r i) x
    · obtain ⟨i,e⟩ := h
      exact (f.hitBound g uniq full hx (f.block i) e).1
    push Not at h
    apply (nonempty x hx _).elim
    rw [f.hits g]
    exact sum_eq_zero fun i _ => by rw [zero (h i).1,zero (h i).2,add_zero]
  have size : (D.card : ℤ) = 6 := by
    unfold D
    rw [← sum_boole, ← show 6 + S G 12 u = 6 by rw [zeroS,add_zero], ← f.rows g]
    refine sum_congr rfl fun x hx => ?_
    have := lo x hx
    have := f.blue g hx
    have := tpos hm x
    split <;> omega
  have clique (x) (hx : x ∈ D) (y) (hy : y ∈ D) (ne : x ≠ y) : G x y := by
    obtain ⟨hx,cx⟩ := mem_filter.mp hx
    obtain ⟨hy,cy⟩ := mem_filter.mp hy
    have ex : ∃ i, miss G (l i) (r i) y = 1 := by
      by_contra! h
      have le : ∑ _i : Fin 6, (1:ℤ) ≤ c G u y := by
        rw [f.hits g]
        refine sum_le_sum fun i _ => ?_
        have := h i
        unfold miss at this
        have := bit G (l i) y
        have := bit G (r i) y
        omega
      simp [cy] at le
    obtain ⟨i,mi⟩ := ex
    have p := f.block i
    have z := sum_erase_eq_sub (f := miss G (l i) (r i)) hy
    rw [f.missing g full p,mi,sub_self] at z
    have mx := (sum_eq_zero_iff_of_nonneg (fun v hv => p.nonneg v (mem_erase.mp hv).2)).mp
      z x (mem_erase.mpr ⟨ne,hx⟩)
    have e : G (l i) x ∨ G (r i) x := by
      by_contra! n
      simp [miss,zero n.1,zero n.2] at mx
    exact (f.hitBound g uniq full hx p e).2 cx y hy mi
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp (show 1 < D.card by omega)
  have sub : (D.erase x).erase y ⊆ H G x ∩ H G y := by
    intro v hv
    obtain ⟨vy,hv⟩ := mem_erase.mp hv
    obtain ⟨vx,hv⟩ := mem_erase.mp hv
    exact mem_inter.mpr ⟨memH.mpr (clique x hx v hv vx.symm),memH.mpr (clique y hy v hv vy.symm)⟩
  have n := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx] at n
  have h := g.red (clique x hx y hy ne)
  rw [redCard] at h
  omega

-- An empty row leaves twenty full rows. For each column its overlaps sum
-- to 60, so all ten blue bounds in that column are attained.
private theorem Frame.balanced (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (uniq : Unique G) (full : ∀ a, G u a → deg G a = 12)
    (rows : ∀ y ∈ B G u, c G u y = 0 ∨ c G u y = 6)
    (ha : G u a) (hb : G u b) :
    ov G u a b = (if b = a then 5 else 0) + 5 - 5 * A G a b := by
  have ea : ext G u a = 10 := by rw [f.column g ha,t,full a ha]; decide
  have total : ∑ j ∈ H G u, ov G u a j = 60 := by
    have e : ∑ j ∈ H G u, ov G u a j = 6 * ext G u a := by
      unfold ov localC ext
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [← mul_sum, show ∑ j ∈ H G u, A G j y = c G u y by
        rw [← common]; exact sum_congr rfl fun j _ => flipA g j y]
      rcases rows y hy with h|h
      · have le := single (f := A G y) (fun j (_ : j ∈ H G u) => by
          have := bit G y j; omega) (memH.mpr ha)
        rw [common,flipA g y a,h] at le
        rw [h,mul_zero]
        have := bit G a y
        omega
      · rw [h,mul_comm]
    rw [e,ea]; decide
  let bound := fun j => (if j = a then (5:ℤ) else 0) + 5 - 5 * A G a j
  have le (j) (hj : j ∈ H G u) : ov G u a j ≤ bound j := by
    unfold bound
    by_cases h : j = a
    · subst j
      simp only [ov,localC,sqbit,zero (g.loop a),if_true]
      unfold ext at ea
      omega
    rw [if_neg h]
    have pos := lcPos G (H G u) a j
    by_cases e : G a j
    · have := ovCount g ha (memH.mp hj)
      rw [uniq a (full a ha) j e] at this
      rw [one e]; omega
    · have v := ovBlue g ha (memH.mp hj) ⟨Ne.symm h,e⟩
      rw [full a ha,full j (memH.mp hj)] at v
      rw [zero e]; omega
  have eq : ∑ j ∈ H G u, bound j = 60 := by
    unfold bound
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,common,f.unique a ha,sum_ite_eq',
      if_pos (memH.mpr ha),sum_const,nsmul_eq_mul,sizeH,f.root]
    decide
  exact tight le (eq.trans total.symm).le b (memH.mpr hb)

private theorem Frame.agreements (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (uniq : Unique G) (full : ∀ a, G u a → deg G a = 12)
    (rows : ∀ y ∈ B G u, c G u y = 0 ∨ c G u y = 6)
    (hx : x ∈ B G u) (cx : c G u x = 6) :
    let L := H G u ∩ H G x
    (∑ y ∈ B G u, count G L y) = 60 ∧
    (∑ y ∈ B G u, count G L y * (count G L y - 1)) = 150 := by
  let L := H G u ∩ H G x
  have size : (L.card : ℤ) = 6 := (redCard G u x).symm.trans cx
  have first : ∑ y ∈ B G u, count G L y = 60 := by
    rw [swapCount g]
    have e (i) (hi : i ∈ L) : count G (B G u) i = 10 := by
      have h := memH.mp (mem_inter.mp hi).1
      change ext G u i = _
      rw [f.column g h,t,full i h]; decide
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,size]; decide
  have row (i) (hi : i ∈ L) : ∑ j ∈ L, ov G u i j = 35 := by
    obtain ⟨ui,xi⟩ := mem_inter.mp hi
    have e (j) (hj : j ∈ L) : ov G u i j = (if j = i then 5 else 0) + 5 := by
      obtain ⟨uj,xj⟩ := mem_inter.mp hj
      have no : ¬G i j := by
        intro edge
        have le : 1 ≤ ov G u i j := hit hx (g.sym (memH.mp xi)) (g.sym (memH.mp xj))
        have := lcPos G (H G u) i j
        have h := ovCount g (memH.mp ui) (memH.mp uj)
        rw [uniq i (full i (memH.mp ui)) j edge] at h
        omega
      rw [f.balanced g uniq full rows (memH.mp ui) (memH.mp uj),zero no,mul_zero,sub_zero]
    rw [sum_congr rfl e,sum_add_distrib,sum_ite_eq',if_pos hi,sum_const,nsmul_eq_mul,size]
    decide
  have sq : ∑ y ∈ B G u, count G L y * count G L y = ∑ i ∈ L, ∑ j ∈ L, ov G u i j := by
    unfold count ov localC
    conv_rhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm (s := L)]
    refine sum_congr rfl fun y _ => ?_
    simp only [← mul_sum, ← sum_mul]
    rw [show ∑ i ∈ L, A G y i = ∑ i ∈ L, A G i y from
      sum_congr rfl fun i _ => flipA g y i]
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,size] at sq
  refine ⟨first,?_⟩
  change ∑ y ∈ B G u, count G L y * (count G L y - 1) = 150
  simp only [mul_sub,mul_one,sum_sub_distrib,sq,first]
  decide

private theorem Frame.noEmpty (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (hm : AtMost G 12) (uniq : Unique G) (full : ∀ a, G u a → deg G a = 12)
    (zeroS : S G 12 u = 0) {z} (hz : z ∈ B G u) (cz : c G u z = 0) : False := by
  let D := (B G u).erase z
  have size : (D.card : ℤ) = 20 := by
    have := sizeB g u
    rw [f.root] at this
    unfold D
    rw [card_erase_of_mem hz]
    omega
  have all (y) (hy : y ∈ D) : c G u y = 6 := by
    have e : ∑ v ∈ D, (6 - c G u v) = 0 := by
      rw [sum_erase_eq_sub hz,f.rows g,zeroS,cz]; decide
    have nn (v) (hv : v ∈ D) := (tpos hm v).trans (f.blue g (mem_erase.mp hv).2)
    have := (sum_eq_zero_iff_of_nonneg nn).mp e y hy
    omega
  have rows (y) (hy : y ∈ B G u) : c G u y = 0 ∨ c G u y = 6 := by
    by_cases h : y = z
    · exact .inl (h ▸ cz)
    · exact .inr (all y (mem_erase.mpr ⟨h,hy⟩))
  have ex : ∃ x ∈ D, ¬G z x := by
    by_contra! h
    have le := Int.ofNat_le.mpr (card_le_card (show D ⊆ H G z from
      fun y hy => memH.mpr (h y hy)))
    rw [size,sizeH] at le
    have := hm z
    omega
  obtain ⟨x,xd,zx⟩ := ex
  have hx := (mem_erase.mp xd).2
  have cx := all x xd
  have dx : deg G x = 12 := by
    have h := f.blue g hx
    unfold t at h
    have := hm x
    omega
  let L := H G u ∩ H G x
  let q := count G L
  have qz : q z = 0 := by
    have le := countMono (show L ⊆ H G u from inter_subset_left) G z
    change q z ≤ ∑ j ∈ H G u, A G z j at le
    rw [common] at le
    exact le_antisymm (le.trans_eq cz) (count0 G L z)
  have qx : q x = 6 := (countAll (show L ⊆ H G x from inter_subset_right)).trans
    ((redCard G u x).symm.trans cx)
  have moments : (∑ y ∈ B G u, q y) = 60 ∧ (∑ y ∈ B G u, q y * (q y - 1)) = 150 :=
    f.agreements g uniq full rows hx cx
  have variance : ∑ y ∈ D, (q y - 3)^2 = 30 := by
    have e (y) : (q y - 3)^2 = q y * (q y - 1) - 5 * q y + 9 := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,size]
    unfold D
    rw [sum_erase_eq_sub hz,sum_erase_eq_sub hz,moments.1,moments.2,qz]
    decide
  have neighbors : ∑ y ∈ D, A G x y = 6 := by
    rw [sum_erase_eq_sub hz,flipA g x z,zero zx,sub_zero]
    have h := splitSum g u (A G x)
    rw [zero (show ¬G x u from fun e => (memB.mp hx).2 (g.sym e)),common,cx] at h
    unfold deg at dx
    omega
  have lower : ∑ y ∈ D, ((if y = x then 9 else 0) + 4 * A G x y) ≤
      ∑ y ∈ D, (q y - 3)^2 := by
    refine sum_le_sum fun y _ => ?_
    by_cases e : y = x
    · subst y; rw [if_pos rfl,zero (g.loop x),qx]; decide
    rw [if_neg e]
    by_cases h : G x y
    · have le := countMono (show L ⊆ H G x from inter_subset_right) G y
      change q y ≤ ∑ j ∈ H G x, A G y j at le
      rw [common] at le
      rw [uniq x dx y h] at le
      rw [one h]
      nlinarith
    · rw [zero h,mul_zero,add_zero]; exact sq_nonneg _
  rw [sum_add_distrib,sum_ite_eq',if_pos xd,← mul_sum,neighbors,variance] at lower
  omega

private theorem Frame.deficit (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (hm : AtMost G 12) (uniq : Unique G) : S G 12 u = 1 := by
  have nn (a) (_ : a ∈ H G u) := tpos hm a
  have pos : 0 ≤ S G 12 u := sum_nonneg nn
  have := f.small g hm
  by_contra ne
  have eq : S G 12 u = 0 := by omega
  have full (a) (ha : G u a) : deg G a = 12 := by
    have e := (sum_eq_zero_iff_of_nonneg nn).mp eq a (memH.mpr ha)
    unfold t at e
    omega
  by_cases h : ∃ z ∈ B G u, c G u z = 0
  · obtain ⟨z,hz,cz⟩ := h
    exact f.noEmpty g hm uniq full eq hz cz
  exact f.noClique g uniq full hm eq fun y hy e => h ⟨y,hy,e⟩

private theorem Frame.total (f : Frame G u l r) (g : BookFree 34 3 15 G)
    (h : S G 12 u = 1) : T G 12 ≤ 8 := by
  have le := sum_le_sum fun y hy => f.blue g (x := y) hy
  rw [f.rows g,h] at le
  rw [T,splitSum g u,← S,h,t,f.root]
  omega

private theorem unitDeficit (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (total : T G 12 ≤ 8) (oneS : ∀ v, deg G v = 12 → S G 12 v = 1) (v) :
    t G 12 v = 0 ∨ t G 12 v = 1 := by
  have ex : ∃ a ∈ H G v, deg G a = 12 := by
    by_contra! h
    have le : ∑ _a ∈ H G v, (1:ℤ) ≤ S G 12 v := by
      unfold S
      refine sum_le_sum fun a ha => ?_
      have := hm a
      have := h a ha
      unfold t
      omega
    rw [sum_const,nsmul_eq_mul,sizeH] at le
    have b := localT g hm v
    unfold t at b
    omega
  obtain ⟨a,ha,da⟩ := ex
  have le : t G 12 v ≤ S G 12 a :=
    single (fun i _ => tpos hm i) (memH.mpr (g.sym (memH.mp ha)))
  rw [oneS a da] at le
  have := tpos hm v
  omega

-- S counts deficient neighbors. Sum over the two degree classes separately.
private theorem degreeCut (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (total : T G 12 ≤ 8) (oneS : ∀ v, deg G v = 12 → S G 12 v = 1) : False := by
  have unit := unitDeficit g hm total oneS
  let D := univ.filter fun v => deg G v = 11
  have ind (v) : t G 12 v = if deg G v = 11 then 1 else 0 := by
    have := unit v
    unfold t at *
    split <;> omega
  have k : (D.card : ℤ) = T G 12 := by simp only [T,ind,sum_boole,D]
  have sq : Q G 12 = T G 12 := by
    unfold Q T
    exact sum_congr rfl fun v _ => by rcases unit v with h|h <;> rw [h] <;> decide
  have inside : ∑ v ∈ D, S G 12 v = 2 * edges G D := by
    rw [← handshake g]
    refine sum_congr rfl fun v _ => ?_
    rw [S,sumH]
    unfold D
    rw [sum_filter]
    simp only [ind,mul_ite,mul_one,mul_zero]
  have le : 2 * edges G D ≤ T G 12 * (T G 12 - 1) := by
    rw [← inside]
    have bound (v) (hv : v ∈ D) : S G 12 v ≤ T G 12 - 1 := by
      have h := localT g hm v
      rw [ind, if_pos (mem_filter.mp hv).2] at h
      omega
    have e := sum_le_sum bound
    rwa [sum_const,nsmul_eq_mul,k] at e
  have nn : 0 ≤ 2 * edges G D := by
    rw [← inside]
    exact sum_nonneg fun v _ => sum_nonneg fun a _ => tpos hm a
  have cross : 34 - T G 12 = 11 * T G 12 - 2 * edges G D := by
    have e : ∑ v, S G 12 v = ∑ v, ((1 - t G 12 v) +
        if deg G v = 11 then S G 12 v else 0) := by
      refine sum_congr rfl fun v _ => ?_
      have h := unit v
      rw [ind]
      split
      · omega
      · rename_i d
        unfold t at h
        rw [oneS v (by omega)]
        decide
    rw [sumS g,sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin,← T,← sum_filter,inside] at e
    omega
  have even := Teven g 12
  have poss : T G 12 = 2 ∨ T G 12 = 4 ∨ T G 12 = 6 ∨ T G 12 = 8 := by omega
  rcases poss with e|e|e|e <;> rw [e] at le cross <;> omega

end Global6P2

theorem b315_d12_6P2_all_roots
    (h12 : ∀ v : Fin 34, deg G v = 12 →
      ∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G v = univ.image w ∧
        (∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j) ∧
        deg G (w 0) = 12 ∧ deg G (w 1) = 12 ∧ deg G (w 2) = 12 ∧ deg G (w 3) = 12 ∧
        ∃ n : Fin 20, rowMult G v ![w 0, w 1, w 2, w 3] = histogram n ∧
          (n = 18 ∨ n = 19) ∧
          ∀ k : Fin 4, ∀ x ∈ B G v,
            ¬(G (w (otherLeft k)) x ∧ G (w (otherRight k)) x))
    (v : Fin 34) (dv : deg G v = 12) :
    (∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G v = univ.image w ∧
      (∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j) ∧
      ∀ i : Fin 6, ov G v (w (left i)) (w (right i)) = 0) ∧
    (∀ a, G v a → c G v a = 1) := by
  obtain ⟨w,inj,img,adj,_,_,_,_,n,h,last,tail⟩ := h12 v dv
  obtain ⟨sep,uniq⟩ := b315_d12_6P2_local inj img adj h last tail
  exact ⟨⟨w,inj,img,adj,sep⟩,uniq⟩

theorem b315_d12_6P2_global_kill
    {G : Fin 34 → Fin 34 → Prop}
    (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (h12 : ∀ v : Fin 34, deg G v = 12 →
      ∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G v = univ.image w ∧
        (∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j) ∧
        deg G (w 0) = 12 ∧ deg G (w 1) = 12 ∧ deg G (w 2) = 12 ∧ deg G (w 3) = 12 ∧
        ∃ n : Fin 20, rowMult G v ![w 0, w 1, w 2, w 3] = histogram n ∧
          (n = 18 ∨ n = 19) ∧
          ∀ k : Fin 4, ∀ x ∈ B G v,
            ¬(G (w (otherLeft k)) x ∧ G (w (otherRight k)) x)) :
    False := by
  obtain ⟨u,hu⟩ := not_forall.mp (lower315 g)
  have du : deg G u = 12 := by have := hm u; omega
  have roots := b315_d12_6P2_all_roots h12
  have uniq : Unique G := fun v dv => (roots v dv).2
  have frames (v) (dv : deg G v = 12) : ∃ l r, Frame G v l r := by
    obtain ⟨w,inj,img,adj,sep⟩ := (roots v dv).1
    exact ⟨_,_,frame dv inj img adj ⟨sep,uniq v dv⟩⟩
  have oneS (v) (dv : deg G v = 12) : S G 12 v = 1 := by
    obtain ⟨_,_,f⟩ := frames v dv
    exact f.deficit g hm uniq
  obtain ⟨_,_,f⟩ := frames u du
  exact degreeCut g hm (f.total g (oneS u du)) oneS

end SATReductions
