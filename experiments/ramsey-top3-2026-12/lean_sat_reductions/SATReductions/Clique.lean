import SATReductions.Ten
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) (m : AtMost R 11)
    {u v x : Fin 32}

def Clique (R : Fin 32 → Fin 32 → Prop) (L : Finset (Fin 32)) :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → R i j
def K4 (R : Fin 32 → Fin 32 → Prop) (L) := L.card = 4 ∧ Clique R L
variable {L : Finset (Fin 32)}
include h
theorem cliqueIff : Clique R L ↔ ∀ i ∈ L, count R L i = L.card - (1:ℤ) := by
  have b (i) (j) (_ : j ∈ L) : A R i j ≤ 1 - if j=i then 1 else 0 := by
    split
    next e => subst j; rw [zero (h.loop i)]; omega
    next => have := bit R i j; omega
  have e (i) (hi : i ∈ L) : ∑ j ∈ L, ((1:ℤ) - if j=i then 1 else 0) = L.card - (1:ℤ) := by
    rw [sum_sub_distrib]; simp [hi]
  constructor
  · intro a i hi
    rw [← e i hi]
    refine sum_congr rfl fun j hj => ?_
    by_cases d : i = j
    · subst j; simp [zero (h.loop i)]
    simp [one (a i hi j hj d),Ne.symm d]
  intro a i hi j hj d
  have z := a i hi
  rw [← e i hi] at z
  have y := tight (b i) z.ge j hj
  by_contra r
  simp [zero r,Ne.symm d] at y

theorem kData (k : K4 R L) :
    (∀ i ∈ L, count R L i = 3) ∧ (∀ i ∈ Lᶜ, count R L i ≤ 1) ∧
    ∑ i ∈ L, deg R i ≤ 40 := by
  have a (i) (hi : i ∈ L) : count R L i = 3 := by
    rw [(cliqueIff h).mp k.2 i hi,k.1]; decide
  have b (i) (hi : i ∈ L) :
      ∑ j ∈ L, c R i j ≤ deg R i + 6 := by
    have le : ∑ j ∈ L, c R i j ≤ ∑ j ∈ L, (2 + if j=i then deg R i-2 else 0) := by
      refine sum_le_sum fun j hj => ?_
      split
      next e => subst j; rw [diag]; omega
      next e => have := h.red (k.2 i hi j hj (Ne.symm e)); omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,k.1,sum_ite_eq',if_pos hi] at le
    omega
  have z := sum_le_sum b
  rw [← secondMoment h,sum_add_distrib,← firstMoment h,sum_const,nsmul_eq_mul,k.1,
      ← sum_add_sum_compl L,← sum_add_sum_compl L (count R L)] at z
  have q : ∑ i ∈ L, count R L i ^ 2 = 36 := by
    rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (a i hi)), sum_const,nsmul_eq_mul,k.1]
    decide
  have w : ∑ i ∈ L, count R L i = 12 := by rw [sum_congr rfl a,sum_const,nsmul_eq_mul,k.1]; decide
  have c1 (i) (hi : i ∈ Lᶜ) : count R L i ≤ 1 := by
    have eq := tight (S:=Lᶜ) (f:=count R L) (k:=fun j => count R L j ^ 2)
      (fun j _ => by nlinarith [convex (count R L j) 0]) (by omega) i hi
    nlinarith
  refine ⟨a,c1,?_⟩
  have ub := sum_le_sum c1
  have size := card_add_card_compl L
  rw [k.1,Fintype.card_fin] at size
  rw [sum_const,nsmul_eq_mul] at ub
  rw [← firstMoment h,← sum_add_sum_compl L]
  omega

theorem cSum (L : Finset (Fin 32)) (x) :
    ∑ i ∈ L, c R x i = ∑ y ∈ H R x, count R L y := by
  simp_rw [← common]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => flipA h j i

variable (lo : Floor R 10)
include lo
theorem kTen (k : K4 R L) :
    (∀ i ∈ L, deg R i = 10) ∧ (∀ i ∈ Lᶜ, count R L i = 1) := by
  obtain ⟨_,b,d⟩ := kData h k
  have l := sumLow L (deg R) (a:=10) fun i _ => lo i
  rw [k.1] at l
  have size := card_add_card_compl L
  rw [k.1,Fintype.card_fin] at size
  constructor
  · intro i hi
    exact (tight (S:=L) (f:=fun _ => 10) (k:=deg R) (fun i _ => lo i)
      (by rw [sum_const,nsmul_eq_mul,k.1]; omega) i hi).symm
  have a : ∑ i ∈ L, count R L i = 12 := by
    rw [sum_congr rfl (kData h k).1,sum_const,nsmul_eq_mul,k.1]; decide
  rw [← firstMoment h,← sum_add_sum_compl L] at l
  exact tight b (by rw [sum_const,nsmul_eq_mul]; omega)

include m
theorem kOutside (k : K4 R L) (bx : x ∈ Lᶜ) :
    deg R x = 11 ∧ ∀ i ∈ L, R x i → 1 ≤ c R x i := by
  obtain ⟨d,r⟩ := kTen h lo k
  have a : ∑ i ∈ L, c R x i = deg R x + 2 := by
    rw [cSum h]
    have eq (y) (_ : y ∈ H R x) : count R L y = 1 + 2*(if y ∈ L then (1:ℤ) else 0) := by
      by_cases hy : y ∈ L
      · rw [(kData h k).1 y hy, if_pos hy]; decide
      rw [r y (mem_compl.mpr hy), if_neg hy]; decide
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sizeH]
    have e : ∑ y ∈ H R x, (if y ∈ L then (1:ℤ) else 0) = 1 := by
      rw [← sum_filter,show (H R x).filter (· ∈ L) = L.filter (R x) by ext; simp [and_comm],
        sum_filter]
      exact r x bx
    rw [e]; ring
  have b (i) (hi : i ∈ L) : c R x i ≤ deg R x - 7 - A R x i := by
    by_cases adj : R x i
    · have := h.red adj
      have := lo x
      rw [one adj]
      omega
    have ne : x ≠ i := by rintro rfl; exact mem_compl.mp bx hi
    have e := cap h ne adj
    rw [d i hi] at e
    rw [zero adj]; omega
  have e := sum_le_sum b
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,k.1,a,show ∑ i ∈ L, A R x i = 1 from r x bx] at e
  have dx : deg R x = 11 := by have := m x; omega
  refine ⟨dx,fun i hi adj => ?_⟩
  have le : ∑ j ∈ L, c R x j ≤ ∑ j ∈ L, (4 + if j=i then c R x i - 4 else 0) := by
    refine sum_le_sum fun j hj => ?_
    split
    next eq => subst j; omega
    next => have := b j hj; have := bit R x j; omega
  rw [a,sum_add_distrib,sum_const,nsmul_eq_mul,k.1,sum_ite_eq',if_pos hi] at le
  omega

theorem kFour (k : K4 R L) :
    T R 11 = 4 ∧ L = Low R 10 ∧ ∀ i ∈ L, ∀ j ∈ H R i, 1 ≤ c R i j := by
  have eq : L = Low R 10 := by
    ext i
    rw [lowMem]
    refine ⟨(kTen h lo k).1 i, fun di => ?_⟩
    by_contra b
    have := (kOutside h m lo k (mem_compl.mpr b)).1
    omega
  refine ⟨by rw [(tenData m lo).1,← eq,k.1]; decide,eq,?_⟩
  intro i hi j hj
  by_cases a : j ∈ L
  · have z := countMono (show L.erase i ⊆ H R i from by
      intro y hy
      obtain ⟨dy,hy⟩ := mem_erase.mp hy
      exact memH.mpr (k.2 i hi y hy (Ne.symm dy))) R j
    rw [show count R (H R i) j = c R i j from common R i j] at z
    have e := (kData h k).1 j a
    unfold count at e z
    rw [← add_sum_erase L (A R j) hi,one (h.sym (memH.mp hj))] at e
    omega
  rw [csym]
  exact (kOutside h m lo k (mem_compl.mpr a)).2 i hi (h.sym (memH.mp hj))

theorem minRoot (a : MinimumK R u) :
    p R u ≤ 3 ∧ (p R u = 3 → K4 R (Low R 10)) := by
  have t := (tenTable h m lo ⟨u,a.1⟩).2
  have l := sumLow (Low R 10) (count R (Low R 10)) a.2
  rw [← (tenData m lo).1] at l
  have s := (tenRoot h m lo a.1).2
  have d := a.1
  change T R 11 * count R (Low R 10) u ≤ z R (Low R 10) at l
  have res : p R u ≤ 3 ∧ (p R u = 3 → T R 11 = 4 ∧ count R (Low R 10) u = 3) := by
    unfold p
    rcases t with ⟨b,y⟩|⟨b,y⟩|⟨b,y⟩|⟨b,y⟩|⟨b,y⟩|⟨b,y⟩ <;> rw [b] at l <;> omega
  refine ⟨res.1, fun p3 => ?_⟩
  obtain ⟨size,k⟩ := res.2 p3
  rw [(tenData m lo).1] at size
  refine ⟨by omega,(cliqueIff h).mpr ?_⟩
  intro i hi
  have z := a.2 i hi
  have ub : ∑ j ∈ Low R 10, A R i j ≤ ∑ j ∈ Low R 10, ((1:ℤ) - if j=i then 1 else 0) := by
    refine sum_le_sum fun j _ => ?_
    split
    next e => subst j; rw [zero (h.loop i)]; omega
    next => have := bit R i j; omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',if_pos hi] at ub
  unfold count at *
  omega

def TriangleIn (R : Fin 32 → Fin 32 → Prop) (u) (L) :=
  L ⊆ H R u ∧ L.card = 3 ∧ Clique R L

omit m lo in
theorem triangleK4 (a : TriangleIn R u L) : K4 R (insert u L) := by
  obtain ⟨sub,size,cl⟩ := a
  have b : u ∉ L := fun hu => h.loop u (memH.mp (sub hu))
  refine ⟨by rw [card_insert_of_notMem b,size],?_⟩
  intro i hi j hj d
  rcases mem_insert.mp hi with rfl|il <;> rcases mem_insert.mp hj with rfl|jl
  · exact (d rfl).elim
  · exact memH.mp (sub jl)
  · exact h.sym (memH.mp (sub il))
  exact cl i il j jl d

theorem triangleExclusions (a : TriangleIn R u L) :
    T R 11 = 4 ∧ (∀ M, TriangleIn R u M → M = L) ∧ ∀ j ∈ H R u, 1 ≤ c R u j := by
  obtain ⟨t,eq,b⟩ := kFour h m lo (triangleK4 h a)
  refine ⟨t,fun M hm => ?_,b u (mem_insert_self _ _)⟩
  have e := (kFour h m lo (triangleK4 h hm)).2.1
  have bl : u ∉ L := fun hu => h.loop u (memH.mp (a.1 hu))
  have bm : u ∉ M := fun hu => h.loop u (memH.mp (hm.1 hu))
  have er := congrArg (fun S : Finset _ => S.erase u) (e.trans eq.symm)
  simpa [bl,bm] using er
