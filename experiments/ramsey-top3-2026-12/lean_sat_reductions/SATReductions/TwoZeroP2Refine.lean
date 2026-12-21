import SATReductions.TwoZeroP2

noncomputable section
open Finset
open scoped Classical
namespace SATReductions

variable {G : Fin 34 → Fin 34 → Prop} {u : Fin 34}

namespace TwoZeroP2

private def parent (d : Bool) : Fin 20 := if d then 19 else 18

-- Counts with last bit 1, in the same binary order as counts.
private def red (d : Bool) (a : ℤ) (p : Fin 4 → Bool) : ℤ :=
  let b := d.toInt
  ![1-b,b,0,0,b,a-b,5-a,0,0,5-a,a,0,0,0,0,0] (code p)

private def firstFour (p : Fin 5 → Bool) := ![p 0,p 1,p 2,p 3]

private def splitHist (d : Bool) (a : ℤ) (p : Fin 5 → Bool) : ℤ :=
  let q := firstFour p
  if p 4 then red d a q else histogram (parent d) q - red d a q

-- Manifest cases 18..20 use a = 0..2, cases 21..25 use a = 1..5.
def hist5 (i : Fin 8) : (Fin 5 → Bool) → ℤ :=
  if i.val < 3 then splitHist false i.val else splitHist true (i.val - 2 : ℤ)

private def rows : Finset (Fin 4 → Bool) :=
  {![true,false,true,false], ![true,false,false,true], ![false,true,true,false],
   ![false,true,false,true], ![false,false,false,false], ![false,true,false,false],
   ![false,false,false,true]}

private theorem outside : ∀ d p, p ∉ rows → histogram (parent d) p = 0 := by decide

variable {v : Fin 4 → Fin 34} {z : Fin 34} {d : Bool}

-- Split each old row according to adjacency to the isolated vertex z.
private def hits (G : Fin 34 → Fin 34 → Prop) (u : Fin 34) (v : Fin 4 → Fin 34)
    (z : Fin 34) (p : Fin 4 → Bool) :=
  ∑ x ∈ B G u with incidence G v x = p, A G z x

private theorem hitBounds (p) :
    0 ≤ hits G u v z p ∧ hits G u v z p ≤ rowMult G u v p := by
  unfold hits A rowMult
  rw [sum_boole]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (card_filter_le _ _)⟩

private theorem groupHits (h : rowMult G u v = histogram (parent d)) (z : Fin 34)
    (f : (Fin 4 → Bool) → ℤ) :
    ∑ p ∈ rows, f p * hits G u v z p =
      ∑ x ∈ B G u, f (incidence G v x) * A G z x := by
  have supp (x) (hx : x ∈ B G u) : incidence G v x ∈ rows := by
    by_contra hn
    have pos : 0 < rowMult G u v (incidence G v x) :=
      Int.ofNat_lt.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
    rw [h, outside d _ hn] at pos
    exact lt_irrefl _ pos
  rw [← sum_fiberwise_of_maps_to supp]
  refine sum_congr rfl fun p _ => ?_
  rw [hits, mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

private theorem fifthColumn (p : Fin 5 → Bool) :
    rowMult G u ![v 0,v 1,v 2,v 3,z] p =
      if p 4 then hits G u v z (firstFour p)
      else rowMult G u v (firstFour p) - hits G u v z (firstFour p) := by
  have pair (x) : incidence G ![v 0,v 1,v 2,v 3,z] x = p ↔
      incidence G v x = firstFour p ∧ (if G z x then true else false) = p 4 := by
    have eq : ∀ a b : Fin 5 → Bool, a = b ↔ firstFour a = firstFour b ∧ a 4 = b 4 := by
      decide
    rw [eq]
    have e : firstFour (incidence G ![v 0,v 1,v 2,v 3,z] x) = incidence G v x := by
      simp only [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero]
      repeat' constructor
    rw [e]
    rfl
  unfold rowMult hits
  rw [← sum_boole, ← sum_boole, sum_filter]
  cases h : p 4 <;> simp only [Bool.false_eq_true, if_false, if_true, ← sum_sub_distrib]
  all_goals
    refine sum_congr rfl fun x _ => ?_
    by_cases b : G z x <;> simp [pair, h, b, A]

-- On each of the first two edges the column bounds count at least 12 hits
-- among 11 vertices. The unique row missing both endpoints must be hit.
private theorem solveHits (k : (Fin 4 → Bool) → ℤ)
    (bounds : ∀ p, 0 ≤ k p ∧ k p ≤ histogram (parent d) p)
    (total : ∑ p ∈ rows, k p ≤ 11)
    (cols : ∀ i, 6 ≤ ∑ p ∈ rows, if p i then 0 else k p) :
    ∃ a : Fin 6, d.toInt ≤ (a.val : ℤ) ∧ k = red d a.val := by
  have h0 := cols 0
  have h1 := cols 1
  have h2 := cols 2
  have h3 := cols 3
  simp [rows, Matrix.vecCons_inj] at total h0 h1 h2 h3
  have small : ∀ b,
      histogram (parent b) ![false,false,false,false] = 1 - b.toInt ∧
      histogram (parent b) ![false,true,false,false] = b.toInt ∧
      histogram (parent b) ![false,false,false,true] = b.toInt ∧
      histogram (parent b) ![true,false,true,false] = 5 := by decide
  obtain ⟨bz,bu,bw,ba⟩ := small d
  have hz := bounds ![false,false,false,false]
  have hu := bounds ![false,true,false,false]
  have hw := bounds ![false,false,false,true]
  have ha := bounds ![true,false,true,false]
  have hb := bounds ![false,true,false,true]
  let a : Fin 6 := ⟨(k ![true,false,true,false]).toNat, by omega⟩
  have ea : (a.val : ℤ) = k ![true,false,true,false] := Int.toNat_of_nonneg ha.1
  refine ⟨a, by omega, ?_⟩
  funext p
  by_cases hp : p ∈ rows
  · simp only [rows, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ea.symm
    · change _ = 5 - (a.val : ℤ); omega
    · change _ = 5 - (a.val : ℤ); omega
    · change _ = (a.val : ℤ) - d.toInt; omega
    · change _ = 1 - d.toInt; omega
    · change _ = d.toInt; omega
    · change _ = d.toInt; omega
  · have zero : ∀ b (i : Fin 6) q, q ∉ rows → red b i.val q = 0 := by decide
    rw [zero d a p hp]
    exact le_antisymm ((bounds p).2.trans_eq (outside d p hp)) (bounds p).1

private theorem splitAtIsolate (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (hz : G u z) (cz : c G u z = 0) (hv : ∀ i, G u (v i))
    (pairs : ∀ i, BluePair G (v i) z) (h : rowMult G u v = histogram (parent d)) :
    ∃ a : Fin 6, d.toInt ≤ (a.val : ℤ) ∧
      rowMult G u ![v 0,v 1,v 2,v 3,z] = splitHist d a.val := by
  have size := extCount g hz
  rw [cz] at size
  have total : ∑ p ∈ rows, hits G u v z p ≤ 11 := by
    have e := groupHits h z (fun _ => 1)
    simp only [one_mul] at e
    rw [e]
    change ext G u z ≤ 11
    have := hm z
    omega
  have cols (i) : 6 ≤ ∑ p ∈ rows, if p i then 0 else hits G u v z p := by
    have e := groupHits h z (fun p => if p i then 0 else 1)
    simp only [ite_mul,zero_mul,one_mul] at e
    have diff : (∑ p ∈ rows, if p i then 0 else hits G u v z p) =
        ext G u z - ov G u (v i) z := by
      rw [e, ext, ov, localC, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases b : G (v i) x <;> simp [incidence,A,b]
    rw [diff]
    have := ovBlue g (hv i) hz (pairs i)
    have := lcPos G (H G u) (v i) z
    have := hm (v i)
    omega
  have bounds (p) := hitBounds (G := G) (u := u) (v := v) (z := z) p
  simp only [h] at bounds
  obtain ⟨a,ha,eq⟩ := solveHits _ bounds total cols
  refine ⟨a,ha,?_⟩
  funext p
  rw [fifthColumn, h, eq]
  rfl

private theorem swapRows {m : ℕ} (v : Fin m → Fin 34) (i j : Fin m) (p : Fin m → Bool) :
    rowMult G u (v ∘ Equiv.swap i j) p = rowMult G u v (p ∘ Equiv.swap i j) := by
  unfold rowMult
  congr 2
  refine filter_congr fun x _ => ?_
  change incidence G v x ∘ Equiv.swap i j = p ↔ _
  constructor
  · intro e; rw [← e]; funext k; simp
  · intro e; rw [e]; funext k; simp

-- Only parent 18 admits the first-edge reversal, sending a to 5 - a.
private theorem canonical : ∀ d (a : Fin 6), d.toInt ≤ (a.val : ℤ) →
    ∃ i : Fin 8, parent d = (if i.val < 3 then 18 else 19) ∧
      ((∀ p, splitHist d a.val p = hist5 i p) ∨
       (d = false ∧ ∀ p, splitHist d a.val (p ∘ Equiv.swap 0 1) = hist5 i p)) := by
  decide +kernel

private theorem relabel {w : Fin 12 → Fin 34} {E : List (ℕ × ℕ)}
    (inj : Function.Injective w) (img : H G u = univ.image w)
    (adj : ∀ i j, G (w i) (w j) ↔ TableEdge E i j) (f : Equiv.Perm (Fin 12))
    (aut : ∀ i j, TableEdge E (f i) (f j) ↔ TableEdge E i j) :
    Function.Injective (w ∘ f) ∧ H G u = univ.image (w ∘ f) ∧
      ∀ i j, G ((w ∘ f) i) ((w ∘ f) j) ↔ TableEdge E i j := by
  refine ⟨inj.comp f.injective, ?_, fun i j => (adj _ _).trans (aut i j)⟩
  rw [img, ← image_image, image_univ_of_surjective f.surjective]

end TwoZeroP2

open TwoZeroP2

theorem b315_d12_5P2_2P1_reduces_to_26 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_5P2_2P1) :
    ∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G u = univ.image w ∧
      (∀ i j, G (w i) (w j) ↔ TableEdge table_d12_5P2_2P1 i j) ∧
      deg G (w 0) = 12 ∧ deg G (w 1) = 12 ∧ deg G (w 2) = 12 ∧ deg G (w 3) = 12 ∧
      ∃ n, rowMult G u ![w 0,w 1,w 2,w 3] = histogram n ∧
        (n.val < 18 ∨ ∃ i : Fin 8, n = (if i.val < 3 then 18 else 19) ∧
          rowMult G u ![w 0,w 1,w 2,w 3,w 10] = hist5 i) := by
  obtain ⟨w,inj,img,adj,d0,d1,d2,d3,n,h⟩ := b315_d12_5P2_2P1_reduces_to_20 g hm r
  by_cases lt : n.val < 18
  · exact ⟨w,inj,img,adj,d0,d1,d2,d3,n,h,.inl lt⟩
  obtain ⟨d,rfl⟩ := (show ∀ m : Fin 20, ¬m.val < 18 → ∃ b, m = parent b by decide) n lt
  have mem (i) : G u (w i) := memH.mp (by rw [img]; exact mem_image_of_mem w (mem_univ i))
  have iso (j : Fin 12) : ¬G (w 10) (w j) := by
    rw [adj]
    exact (show ∀ k : Fin 12, ¬TableEdge table_d12_5P2_2P1 10 k by unfold TableEdge; decide) j
  have cz : c G u (w 10) = 0 := by
    rw [← common, img, sum_image inj.injOn]
    exact sum_eq_zero fun j _ => zero (iso j)
  let v := ![w 0,w 1,w 2,w 3]
  have front (i : Fin 4) : G u (v i) ∧ BluePair G (v i) (w 10) := by
    have pair (j : Fin 12) (ne : j ≠ 10) : G u (w j) ∧ BluePair G (w j) (w 10) :=
      ⟨mem j,inj.ne ne,fun e => iso j (g.sym e)⟩
    rcases (show ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i with
      rfl|rfl|rfl|rfl <;> simp only [v,Matrix.cons_val] <;> apply pair <;> decide
  obtain ⟨a,ha,rows5⟩ := splitAtIsolate g hm (mem 10) cz
    (fun i => (front i).1) (fun i => (front i).2) h
  obtain ⟨i,hi,straight | ⟨rfl,flip⟩⟩ := canonical d a ha
  · exact ⟨w,inj,img,adj,d0,d1,d2,d3,_,h,.inr ⟨i,hi,rows5.trans (funext straight)⟩⟩
  obtain ⟨inj',img',adj'⟩ := relabel inj img adj (Equiv.swap 0 1) (by unfold TableEdge; decide)
  refine ⟨w ∘ Equiv.swap 0 1,inj',img',adj',d1,d0,d2,d3,18,?_,.inr ⟨i,hi,?_⟩⟩
  · change rowMult G u ![w 1,w 0,w 2,w 3] = histogram 18
    have e : ![w 1,w 0,w 2,w 3] = v ∘ Equiv.swap 0 1 := by simp [v]
    funext p
    rw [e, swapRows, show rowMult G u v = histogram 18 from h]
    exact (show ∀ q, histogram 18 (q ∘ Equiv.swap 0 1) = histogram 18 q by decide) p
  · change rowMult G u ![w 1,w 0,w 2,w 3,w 10] = hist5 i
    have e : ![w 1,w 0,w 2,w 3,w 10] = ![v 0,v 1,v 2,v 3,w 10] ∘ Equiv.swap 0 1 := by
      simp [v]
    funext p
    rw [e, swapRows, rows5, flip]

namespace TwoZeroP2

def otherLeft (k : Fin 4) : Fin 12 := ⟨2 * (k.val + 2), by omega⟩
def otherRight (k : Fin 4) : Fin 12 := ⟨2 * (k.val + 2) + 1, by omega⟩

private def moveBlock (k : Fin 4) : Equiv.Perm (Fin 12) :=
  (Equiv.swap 4 (otherLeft k)).trans (Equiv.swap 5 (otherRight k))

private theorem moveBlock_spec : ∀ k,
    (∀ i j, TableEdge table_d12_6P2 (moveBlock k i) (moveBlock k j) ↔
      TableEdge table_d12_6P2 i j) ∧
    (∀ i, i.val < 4 → moveBlock k i = i) ∧
    moveBlock k 4 = otherLeft k ∧ moveBlock k 5 = otherRight k := by
  unfold TableEdge
  decide +kernel

theorem ov56_invariant (w : Fin 12 → Fin 34) (f : Equiv.Perm (Fin 12))
    (fix : ∀ i, i.val < 6 → f i = i) :
    1 ≤ ov G u ((w ∘ f) 4) ((w ∘ f) 5) ↔ 1 ≤ ov G u (w 4) (w 5) := by
  rw [Function.comp_apply, Function.comp_apply, fix 4 (by decide), fix 5 (by decide)]

private theorem transport (w : Fin 12 → Fin 34) (f : Equiv.Perm (Fin 12))
    (aut : ∀ i j, TableEdge table_d12_6P2 (f i) (f j) ↔ TableEdge table_d12_6P2 i j)
    (fix : ∀ i, i.val < 4 → f i = i)
    (h : ∀ k, ov G u (w (otherLeft k)) (w (otherRight k)) = 0) (k) :
    ov G u (w (f (otherLeft k))) (w (f (otherRight k))) = 0 := by
  have tail : 4 ≤ (f (otherLeft k)).val := by
    by_contra! lt
    have eq := f.injective (fix _ lt)
    rw [eq] at lt
    change 2 * (k.val + 2) < 4 at lt
    omega
  have edge : TableEdge table_d12_6P2 (f (otherLeft k)) (f (otherRight k)) :=
    (aut _ _).mpr ((show ∀ l, TableEdge table_d12_6P2 (otherLeft l) (otherRight l) by
      unfold TableEdge; decide) k)
  have cover : ∀ i j : Fin 12, 4 ≤ i.val → TableEdge table_d12_6P2 i j →
      ∃ l, (i = otherLeft l ∧ j = otherRight l) ∨ (i = otherRight l ∧ j = otherLeft l) := by
    unfold TableEdge
    decide
  obtain ⟨l,⟨a,b⟩ | ⟨a,b⟩⟩ := cover _ _ tail edge
  · rw [a,b,h]
  · rw [a,b,← h l]
    simp [ov,localC,mul_comm]

theorem all_other_ov_invariant (w : Fin 12 → Fin 34) (f : Equiv.Perm (Fin 12))
    (aut : ∀ i j, TableEdge table_d12_6P2 (f i) (f j) ↔ TableEdge table_d12_6P2 i j)
    (fix : ∀ i, i.val < 4 → f i = i) :
    (∀ k, ov G u ((w ∘ f) (otherLeft k)) ((w ∘ f) (otherRight k)) = 0) ↔
    (∀ k, ov G u (w (otherLeft k)) (w (otherRight k)) = 0) := by
  refine ⟨fun h k => ?_, transport w f aut fix⟩
  have inv (i j) : TableEdge table_d12_6P2 (f.symm i) (f.symm j) ↔
      TableEdge table_d12_6P2 i j := by simpa using (aut (f.symm i) (f.symm j)).symm
  have fixed (i) (hi : i.val < 4) : f.symm i = i := f.symm_apply_eq.mpr (fix i hi).symm
  simpa using transport (w ∘ f) f.symm inv fixed h k

end TwoZeroP2

theorem b315_d12_6P2_reduces_to_22 (g : BookFree 34 3 15 G) (hm : AtMost G 12)
    (r : RootIso G u 12 table_d12_6P2) :
    ∃ w : Fin 12 → Fin 34, Function.Injective w ∧ H G u = univ.image w ∧
      (∀ i j, G (w i) (w j) ↔ TableEdge table_d12_6P2 i j) ∧
      deg G (w 0) = 12 ∧ deg G (w 1) = 12 ∧ deg G (w 2) = 12 ∧ deg G (w 3) = 12 ∧
      ∃ n, rowMult G u ![w 0,w 1,w 2,w 3] = histogram n ∧
        (n.val < 18 ∨
         (n = 18 ∨ n = 19) ∧ (∃ x ∈ B G u, G (w 4) x ∧ G (w 5) x) ∨
         (n = 18 ∨ n = 19) ∧ (∀ k : Fin 4, ∀ x ∈ B G u,
           ¬(G (w (otherLeft k)) x ∧ G (w (otherRight k)) x))) := by
  obtain ⟨w,inj,img,adj,d0,d1,d2,d3,n,h⟩ := b315_d12_6P2_reduces_to_20 g hm r
  by_cases lt : n.val < 18
  · exact ⟨w,inj,img,adj,d0,d1,d2,d3,n,h,.inl lt⟩
  have last : n = 18 ∨ n = 19 := by omega
  by_cases hit : ∃ k, ∃ x ∈ B G u, G (w (otherLeft k)) x ∧ G (w (otherRight k)) x
  · obtain ⟨k,x,hx,e⟩ := hit
    obtain ⟨aut,fix,l,r⟩ := moveBlock_spec k
    obtain ⟨a,b,c⟩ := relabel inj img adj (moveBlock k) aut
    refine ⟨w ∘ moveBlock k,a,b,c,?_,?_,?_,?_,n,?_,.inr (.inl ⟨last,x,hx,?_⟩)⟩
    all_goals
      simp only [Function.comp_apply,fix 0 (by decide),fix 1 (by decide),
        fix 2 (by decide),fix 3 (by decide),l,r]
      assumption
  · exact ⟨w,inj,img,adj,d0,d1,d2,d3,n,h,
      .inr (.inr ⟨last,fun k x hx e => hit ⟨k,x,hx,e⟩⟩)⟩

end SATReductions
