import SATReductions.Clique
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R) (m : AtMost R 11)
    {u v x : Fin 32}

include h m
omit m in
theorem nineRow (du : deg R u = 9) :
    T R 11 + 4 ≤ 2*S R 11 u ∧ w R 11 5 u = 2*S R 11 u - T R 11 - 4 := by
  have a := row314 h u
  rw [show t R 11 u = 2 by unfold t; omega] at a
  have := wsafe (D:=11) (K:=5) h (by decide) u
  omega

theorem ninePair (du : deg R u = 9) (dv : deg R v = 9) (d : u ≠ v) :
    R u v ∧ c R u v = 2 ∧ ∀ j, R u j → R v j → deg R j = 9 := by
  have a := (nineRow h du).1
  have b := (nineRow h dv).1
  let f := fun j => (A R u j + A R v j - 1)*t R 11 j
  let k := fun j => 2*(A R u j*A R v j)
  have le (j) (_ : j ∈ univ) : f j ≤ k j := by
    have := (low314 h m).2.1 j
    have := tpos m j
    unfold f k
    rcases bit R u j with z|z <;> rcases bit R v j with y|y <;> rw [z,y] <;> omega
  have sf : ∑ j, f j = S R 11 u + S R 11 v - T R 11 := by
    simp [f,S,T,sumH,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  have sk : ∑ j, k j = 2*c R u v := by rw [c,mul_sum]
  have e := sum_le_sum le
  rw [sf,sk] at e
  have adj : R u v := by
    by_contra r
    have := cap h d r
    omega
  have := h.red adj
  refine ⟨adj,by omega,fun j uj vj => ?_⟩
  have y := tight le (by rw [sf,sk]; omega) j (mem_univ j)
  unfold f k t at y
  rw [one uj,one vj] at y
  omega

theorem manyNine (du : deg R u = 9) (dv : deg R v = 9) (d : u ≠ v) :
    K4 R (Low R 9) := by
  obtain ⟨_,e,r⟩ := ninePair h m du dv d
  have cl : Clique R (Low R 9) := fun _ hi _ hj neq =>
    (ninePair h m (lowMem.mp hi) (lowMem.mp hj) neq).1
  have l : ∑ j ∈ Low R 9, A R u j*A R v j = c R u v := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    by_cases a : R u i
    · have b : ¬ R v i := fun b => hi (lowMem.mpr (r i a b))
      rw [zero b,mul_zero]
    rw [zero a,zero_mul]
  have eq (j) (hj : j ∈ Low R 9) :
      A R u j*A R v j = 1 - (if j=u then 1 else 0) - (if j=v then 1 else 0) := by
    by_cases a : j = u
    · subst j; simp [zero (h.loop u),d]
    by_cases b : j = v
    · subst j; simp [zero (h.loop v),Ne.symm d]
    rw [one (cl u (lowMem.mpr du) j hj (Ne.symm a)),
      one (cl v (lowMem.mpr dv) j hj (Ne.symm b)),if_neg a,if_neg b]
    decide
  rw [sum_congr rfl eq,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_ite_eq',sum_ite_eq',if_pos (lowMem.mpr du),if_pos (lowMem.mpr dv)] at l
  exact ⟨by omega,cl⟩

omit m in
theorem weighted (L : Finset (Fin 32)) :
    ∑ i ∈ L, S R 11 i = ∑ j, count R L j * t R 11 j := by
  simp only [S,sumH]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  exact congrArg (· * t R 11 j) (sum_congr rfl fun i _ => flipA h i j)

theorem nineUnique (du : deg R u = 9) (dv : deg R v = 9) : u = v := by
  by_contra ne
  let L := Low R 9
  have k : K4 R L := manyNine h m du dv ne
  obtain ⟨a,b,_⟩ := kData h k
  have ti (i) (hi : i ∈ L) : t R 11 i = 2 := by rw [t,lowMem.mp hi]; decide
  have tl : ∑ i ∈ L, t R 11 i = 8 := by
    rw [sum_congr rfl ti,sum_const,nsmul_eq_mul,k.1]; decide
  have tout : ∑ i ∈ Lᶜ, t R 11 i = T R 11 - 8 := by
    unfold T
    rw [← sum_add_sum_compl L,tl]; ring
  have ub : ∑ i ∈ L, S R 11 i ≤ 24 + (T R 11 - 8) := by
    rw [weighted h,← sum_add_sum_compl L,← tout]
    apply add_le_add
    · rw [sum_congr rfl (fun i hi => congrArg (· * t R 11 i) (a i hi)),← mul_sum,tl]
      decide
    exact sum_le_sum fun i hi => mul_le_of_le_one_left (tpos m i) (b i hi)
  have lb := sumLow L (fun i => 2*S R 11 i) (a:=T R 11+4)
    fun i hi => (nineRow h (lowMem.mp hi)).1
  rw [← mul_sum,k.1] at lb
  have out := sum_nonneg (s:=Lᶜ) fun i _ => tpos m i
  have te : T R 11 = 8 := by omega
  have out0 := tight (S:=Lᶜ) (f:=fun _ => 0) (k:=t R 11)
    (fun i _ => tpos m i) (by rw [tout, sum_const_zero,te]; decide)
  have w0 (i) (hi : i ∈ L) : w R 11 5 i = 0 := by
    have eq := tight (S:=L) (f:=fun _ => 6) (k:=S R 11)
      (fun j hj => by have := (nineRow h (lowMem.mp hj)).1; omega)
      (by rw [sum_const,nsmul_eq_mul,k.1]; omega) i hi
    have := (nineRow h (lowMem.mp hi)).2
    omega
  have ex : ∃ x ∈ Lᶜ, count R L x = 0 := by
    by_contra! no
    have q := sumLow Lᶜ (count R L) (a:=1) fun j hj => by
      have := count0 R L j
      specialize no j hj
      omega
    have e := firstMoment h L
    rw [← sum_add_sum_compl L,sum_congr rfl a,sum_congr rfl
      (show ∀ j ∈ L, deg R j = 9 from fun j hj => lowMem.mp hj),
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,k.1] at e
    have size := card_add_card_compl L
    rw [k.1,Fintype.card_fin] at size
    omega
  obtain ⟨x,hx,cx⟩ := ex
  have nx (i) (hi : i ∈ L) : ¬ R x i := by
    intro adj
    have z := single (S:=L) (f:=A R x) (fun j _ => by have := bit R x j; omega) hi
    unfold count at cx
    rw [one adj] at z
    omega
  have cc (i) (hi : i ∈ L) : c R x i = 3 := by
    have y : E R 11 5 i x ≤ w R 11 5 i :=
      single (fun j _ => Esafe h (by decide) i j) (mem_univ x)
    have neq : i ≠ x := fun e => mem_compl.mp hx (e ▸ hi)
    have no : ¬R i x := fun z => nx i hi (h.sym z)
    rw [E,if_neg neq,if_neg no,ti i hi,← out0 x hx,w0 i hi,csym R i x] at y
    have z := cap h (Ne.symm neq) (nx i hi)
    have := lowMem.mp hi
    have := m x
    omega
  have q : ∑ y ∈ H R x, count R L y ≤ ∑ _y ∈ H R x, (1:ℤ) := by
    refine sum_le_sum fun y hy => b y (mem_compl.mpr ?_)
    exact fun yl => nx y yl (memH.mp hy)
  rw [← cSum h,sum_congr rfl cc,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,k.1,sizeH] at q
  have := m x
  omega

theorem neighborT (du : deg R u = 9) (i) (hi : i ∈ H R u) : t R 11 i ≤ 1 := by
  have n : deg R i ≠ 9 := fun di => ne h (memH.mp hi) (nineUnique h m du di)
  have := (low314 h m).2.1 i
  unfold t at *
  omega

theorem nineOutside (du : deg R u = 9) (bx : x ∈ B R u) : deg R x = 11 := by
  obtain ⟨neq,no⟩ := memB.mp bx
  have n : deg R x ≠ 9 := fun dx => neq (nineUnique h m du dx)
  have ub := m x
  have lb := (low314 h m).2.1 x
  by_contra dx
  have ex : deg R x = 10 := by unfold t at lb; omega
  have tx : t R 11 x = 1 := by unfold t; omega
  -- Sum c(x,i) over H(u). Counting through H(x) instead gives one more than this cap.
  have up (i) (hi : i ∈ H R u) : c R x i ≤ 4-t R 11 i-A R x i := by
    by_cases a : R x i
    · have := neighborT h m du i hi
      have := h.red a
      rw [one a]; omega
    have d : x ≠ i := by rintro rfl; exact no (memH.mp hi)
    have := cap h d a
    rw [zero a,t]; omega
  have upper := sum_le_sum up
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sizeH,du,
    common,cSum h,show ∑ i ∈ H R u, t R 11 i = S R 11 u from rfl] at upper
  let f := fun y => if y ∈ B R u then t R 11 y else 0
  have cut : ∑ y ∈ H R x, f y + 1 ≤ ∑ y ∈ B R u, t R 11 y := by
    have a : ∑ y ∈ insert x (H R x), f y ≤ ∑ y, f y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
        unfold f; split; exact tpos m y; exact le_rfl
    rw [sum_insert (show x ∉ H R x from fun hx => h.loop x (memH.mp hx)),
      show f x = 1 by simp [f,neq,no,tx],add_comm] at a
    refine a.trans_eq ?_
    unfold f
    rw [← sum_filter]
    simp [B]
  have low (y) (hy : y ∈ H R x) :
      3 - A R u y - f y - E R 11 5 u y ≤ count R (H R u) y := by
    have d : u ≠ y := by
      rintro rfl
      exact no (h.sym (memH.mp hy))
    rw [show count R (H R u) y = c R u y from common R u y,E,if_neg d]
    by_cases a : R u y
    · rw [if_pos a,one a]; simp [f,a]
    rw [if_neg a,zero a,show f y = t R 11 y by simp [f,d,a],show t R 11 u = 2 by unfold t; omega]
    omega
  have lower := sum_le_sum low
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sizeH,ex,
    common,csym R x u] at lower
  have le : ∑ y ∈ H R x, E R 11 5 u y ≤ w R 11 5 u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => Esafe h (by decide) u j
  have ew := (nineRow h du).2
  have eq : T R 11 = 2 + S R 11 u + ∑ y ∈ B R u, t R 11 y := by
    rw [T,splitSum h u,show t R 11 u = 2 by unfold t; omega]; rfl
  omega

theorem nineSplit (du : deg R u = 9) :
    Low R 10 ⊆ H R u ∧ T R 11 = S R 11 u + 2 ∧ S R 11 u = ((Low R 10).card:ℤ) := by
  have sub : Low R 10 ⊆ H R u := by
    intro x hx
    by_contra b
    have := lowMem.mp hx
    have := nineOutside h m du (memB.mpr (show u ≠ x ∧ ¬R u x from
      ⟨by rintro rfl; omega,fun a => b (memH.mpr a)⟩))
    omega
  have a : ∑ i ∈ B R u, t R 11 i = 0 := sum_eq_zero fun i hi => by
    rw [t,nineOutside h m du hi]; decide
  refine ⟨sub,?_,?_⟩
  · rw [T,splitSum h u,a,show t R 11 u = 2 by unfold t; omega,S]
    ring
  unfold S
  rw [← sum_subset sub]
  · have eq (i) (hi : i ∈ Low R 10) : t R 11 i = 1 := by rw [t,lowMem.mp hi]; decide
    rw [sum_congr rfl eq]; simp
  intro i hi b
  have := neighborT h m du i hi
  have := tpos m i
  rw [lowMem] at b
  unfold t at *
  omega

theorem exclEight (du : deg R u = 9) (e : S R 11 u = 8) : False := by
  obtain ⟨sub,tt,size⟩ := nineSplit h m du
  let L := Low R 10
  have sl : L.card = 8 := by change S R 11 u = (L.card:ℤ) at size; omega
  have sh : (H R u).card = 9 := by have := sizeH R u; omega
  have sd : (H R u \ L).card = 1 := by rw [card_sdiff_of_subset sub,sh,sl]
  have ub (i) (hi : i ∈ H R u) : count R (H R u) i ≤ 2 := by
    rw [count, common]
    have := h.red (memH.mp hi)
    omega
  have small (M) (s : M ⊆ H R u) : ∑ i ∈ H R u \ L, count R M i ≤ 2 := by
    have a := sum_le_sum (s:=H R u \ L) (g:=fun _ => (2:ℤ))
      (fun i hi => (countMono s R i).trans (ub i (mem_sdiff.mp hi).1))
    rw [sum_const,nsmul_eq_mul,sd] at a
    exact a
  have a := small L sub
  have b := small (H R u) (Subset.refl _)
  have he := paths (D:=11) (K:=5) h (by decide) u
  rw [(nineRow h du).2,e] at he
  unfold p at he
  have x : ∑ i ∈ H R u, count R L i ≤ 16 := by
    rw [swapCount h]
    have l := sum_le_sum (s:=L) (fun i hi => ub i (sub hi))
    rw [sum_const,nsmul_eq_mul,sl] at l
    exact l
  have y : 12 ≤ z R L := by
    change L ⊆ H R u at sub
    have a1 := sum_sdiff (f:=count R L) sub
    have b1 := sum_sdiff (f:=count R (H R u)) sub
    rw [swapCount h (H R u) L] at a1
    rw [show ∑ i ∈ H R u, count R (H R u) i = 2*edges R (H R u) from handshake h _] at b1
    unfold z
    omega
  obtain ⟨q,r⟩ := moments (d:=10) (K:=3) h
    (fun i (_hi : i ∈ L) => lowMem.mp _hi) (by decide)
  rw [splitSum h u,countAll sub,sl] at q r
  -- Use separate integer bounds around 1–2 in H and 2–3 in B.
  have l := sqLower (H R u) (count R L) 1
  have o := sqLower (B R u) (count R L) 2
  rw [sizeB h,du] at o
  rw [sh] at l
  norm_num at q r l o
  omega

theorem nineBranch (du : deg R u = 9) :
    (Low R 9).card = 1 ∧ (Low R 10).card = 6 ∧ (Low R 11).card = 25 ∧
    T R 11 = 8 ∧ (∀ i ∈ H R u, c R u i = 2) ∧
    (∀ i ∈ B R u, deg R i = 11 ∧ c R u i = 3) := by
  obtain ⟨sub,tt,size⟩ := nineSplit h m du
  have ub := card_le_card sub
  have := sizeH R u
  have := evenT h
  have no8 : S R 11 u ≠ 8 := exclEight h m du
  have a := nineRow h du
  have se : S R 11 u = 6 := by
    by_contra nz
    apply no8
    omega
  have we : w R 11 5 u = 0 := by omega
  have ez (i) : E R 11 5 u i = 0 := by
    have le : E R 11 5 u i ≤ w R 11 5 u := single
      (fun j _ => Esafe h (by decide) u j) (mem_univ i)
    have := Esafe (D:=11) (K:=5) h (by decide) u i
    omega
  have n9 : Low R 9 = {u} := by
    ext i
    rw [lowMem,mem_singleton]
    exact ⟨fun di => nineUnique h m di du,fun eq => eq.symm ▸ du⟩
  have n11 : (Low R 11).card = 25 := by
    have eq : Low R 11 = (insert u (Low R 10))ᶜ := by
      ext i
      rw [lowMem,mem_compl,mem_insert,lowMem]
      have := m i
      have := (low314 h m).2.1 i
      have ni : deg R i = 9 ↔ i = u := by rw [← lowMem,n9,mem_singleton]
      unfold t at *
      omega
    rw [eq]
    have l := card_add_card_compl (insert u (Low R 10))
    rw [Fintype.card_fin,card_insert_of_notMem (by simp [du])] at l
    omega
  refine ⟨by rw [n9,card_singleton],by omega,n11,by omega,?_,?_⟩
  · intro i hi
    have r := memH.mp hi
    have e := ez i
    rw [E,if_neg (ne h r),if_pos r] at e
    omega
  intro i hi
  have d := nineOutside h m du hi
  have e := ez i
  rw [E,if_neg (memB.mp hi).1,if_neg (memB.mp hi).2,t,t,du,d] at e
  exact ⟨d,by omega⟩
