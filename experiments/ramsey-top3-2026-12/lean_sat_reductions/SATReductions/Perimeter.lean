import SATReductions.Upper
noncomputable section
open Finset
open scoped Classical
namespace SATReductions
variable {n s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def ext (G : Fin n → Fin n → Prop) (u i : Fin n) := ∑ x ∈ B G u, A G i x
def ov (G : Fin n → Fin n → Prop) (u i j : Fin n) := localC G (B G u) i j
def Targets (n s : ℕ) := (n = 32 ∧ s = 14) ∨ (n = 34 ∧ s = 15)
def BluePair (G : Fin n → Fin n → Prop) (i j) := i ≠ j ∧ ¬G i j

theorem hit2 {L : Finset (Fin n)} {i j k l} (h : k ∈ L) (r : l ∈ L)
    (d : k ≠ l) (a : G i k) (b : G j k) (a' : G i l) (b' : G j l) :
    2 ≤ localC G L i j := by
  have e : ∑ x ∈ ({k,l} : Finset _), A G i x*A G j x ≤ localC G L i j :=
    sum_le_sum_of_subset_of_nonneg (insert_subset h (singleton_subset_iff.mpr r)) (fun x _ _ => prodPos G i j x)
  simpa [d,one a,one b,one a',one b'] using e

def four (a b c d : ℤ) := a*b+a*c+a*d+b*c+b*d+c*d
def mass (G : Fin n → Fin n → Prop) (i j k l x) :=
  A G i x + A G j x + A G k x + A G l x
def pairs (G : Fin n → Fin n → Prop) (i j k l x) :=
  four (A G i x) (A G j x) (A G k x) (A G l x)

theorem rowFour (G : Fin n → Fin n → Prop) (i j k l x) :
    mass G i j k l x ≤ 1 + pairs G i j k l x ∧
    (mass G i j k l x = 1 + pairs G i j k l x →
      1 ≤ mass G i j k l x ∧ mass G i j k l x ≤ 2) := by
  unfold mass pairs four
  rcases bit G i x with a|a <;> rcases bit G j x with b|b <;>
    rcases bit G k x with e|e <;> rcases bit G l x with d|d <;> rw [a,b,e,d] <;> decide

def perimeter (G : Fin n → Fin n → Prop) (u i j k l) :=
  ov G u i j + ov G u j k + ov G u k l + ov G u i l
theorem countFour (G : Fin n → Fin n → Prop) (u i j k l) :
    ext G u i + ext G u j + ext G u k + ext G u l ≤
      ((B G u).card:ℤ) + perimeter G u i j k l + ov G u i k + ov G u j l ∧
    (ext G u i + ext G u j + ext G u k + ext G u l =
      ((B G u).card:ℤ) + perimeter G u i j k l + ov G u i k + ov G u j l →
      ∀ x ∈ B G u, 1 ≤ mass G i j k l x ∧ mass G i j k l x ≤ 2) := by
  have a : ∑ x ∈ B G u, mass G i j k l x = ext G u i + ext G u j + ext G u k + ext G u l := by
    simp [mass,ext,sum_add_distrib]
  have b : ∑ x ∈ B G u, (1+pairs G i j k l x) =
      ((B G u).card:ℤ) + perimeter G u i j k l + ov G u i k + ov G u j l := by
    simp only [pairs,four,perimeter,ov,localC,sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [← a,← b]
  have z := fun x (_ : x ∈ B G u) => (rowFour G i j k l x).1
  exact ⟨sum_le_sum z, fun e x hx => (rowFour G i j k l x).2 (tight z e.ge x hx)⟩

variable (g : BookFree n 3 s G) {i j k l : Fin n}
include g
theorem extCount (hi : G u i) : ext G u i = deg G i - 1 - c G u i := by
  have a := splitSum g u (A G i)
  rw [one (g.sym hi), common] at a
  unfold ext deg
  omega
theorem ovCount (hi : G u i) (hj : G u j) :
    c G i j = 1 + localC G (H G u) i j + ov G u i j := by
  unfold c localC ov
  rw [splitSum g u,one (g.sym hi),one (g.sym hj),mul_one]
  rfl
theorem ovRed (hi : G u i) (hj : G u j) (r : G i j) : ov G u i j ≤ 1 := by
  have := g.red r
  have := ovCount g hi hj
  have := lcPos G (H G u) i j
  omega
theorem opposite (hi : G u i) (hj : G u j) (b : BluePair G i j)
    (h : c G u i + c G u j ≤ 2 + localC G (H G u) i j) :
    (n:ℤ) - s - 4 + ov G u i j ≤ ext G u i + ext G u j := by
  have := cap g b.1 b.2
  have := ovCount g hi hj
  rw [extCount g hi,extCount g hj]
  omega

theorem perimeterBound (target : Targets n s)
    (hi : G u i) (hj : G u j) (hk : G u k) (hl : G u l)
    (b : BluePair G i k) (d : BluePair G j l)
    (a : c G u i + c G u k ≤ 2 + localC G (H G u) i k)
    (e : c G u j + c G u l ≤ 2 + localC G (H G u) j l) :
    deg G u - 3 ≤ perimeter G u i j k l := by
  have := opposite g hi hk b a
  have := opposite g hj hl d e
  have := (countFour G u i j k l).1
  have := sizeB g u
  unfold Targets at target
  omega

theorem cycle4 (target : Targets n s)
    (hi : G u i) (hj : G u j) (hk : G u k) (hl : G u l)
    (a : G i j) (e : G j k) (f : G k l) (z : G i l)
    (b : BluePair G i k) (d : BluePair G j l) : deg G u ≤ 7 := by
  have t := hit2 (memH.mpr hj) (memH.mpr hl) d.1 a (g.sym e) z f
  have y := hit2 (memH.mpr hi) (memH.mpr hk) b.1 (g.sym a) (g.sym z) e (g.sym f)
  have := g.red hi
  have := g.red hj
  have := g.red hk
  have := g.red hl
  have h := perimeterBound g target hi hj hk hl b d (by omega) (by omega)
  unfold perimeter at h
  linarith [ovRed g hi hj a, ovRed g hj hk e, ovRed g hk hl f, ovRed g hi hl z]

theorem path4 (target : Targets n s) (m : AtMost G (deg G u))
    (hi : G u i) (hj : G u j) (hk : G u k) (hl : G u l)
    (a : G i j) (e : G j k) (f : G k l) (z : BluePair G i l)
    (b : BluePair G i k) (d : BluePair G j l)
    (left : c G u i = 1) (right : c G u l = 1) :
    (n:ℤ) - s - 6 ≤ deg G u := by
  have := hit (memH.mpr hj) a (g.sym e)
  have := hit (memH.mpr hk) e (g.sym f)
  have := g.red hj
  have := g.red hk
  have h := perimeterBound g target hi hj hk hl b d (by omega) (by omega)
  unfold perimeter at h
  have := cap g z.1 z.2
  have := ovCount g hi hl
  have := lcPos G (H G u) i l
  linarith [ovRed g hi hj a, ovRed g hj hk e, ovRed g hk hl f, m i, m l]

theorem noThree (target : Targets n s) (hv : G u v) (big : 8 ≤ deg G v)
    (hi : G u i) (hk : G u k) (a : G v i) (e : G v k)
    (b : BluePair G i k) (hx : x ∈ B G u) : ¬ (G x i ∧ G x v ∧ G x k) := by
  rintro ⟨r,t,y⟩
  have := cycle4 g target a (g.sym hv) e (g.sym t) (g.sym hi) hk (g.sym y) (g.sym r) b (memB.mp hx)
  omega

omit g
theorem prefix4 {R : Fin 32 → Fin 32 → Prop} (h : BookFree 32 3 14 R)
    (r : Regular R 11) {u i j k l} (hi : R u i) (hj : R u j) (hk : R u k) (hl : R u l)
    (a : R i j) (e : R j k) (f : R k l) (z : BluePair R i l)
    (b : BluePair R i k) (d : BluePair R j l) (left : c R u i = 1) :
    (∀ x ∈ B R u, 1 ≤ mass R i j k l x ∧ mass R i j k l x ≤ 2) ∧
    ov R u i j = 1 ∧ ov R u i k = 3 ∧ ov R u i l = 4 ∧ ov R u j k = 1 ∧
    ov R u j l = 3 ∧ ov R u k l = 1 := by
  have := hit (memH.mpr hj) a (h.sym e)
  have := hit (memH.mpr hk) e (h.sym f)
  have := lcPos R (H R u) i l
  have := ovCount h hi hl
  have := ovCount h hi hk
  have := ovCount h hj hl
  have := cap h b.1 b.2
  have := cap h d.1 d.2
  have := cap h z.1 z.2
  have := ovRed h hi hj a
  have := ovRed h hj hk e
  have := ovRed h hk hl f
  have := h.red hj
  have := h.red hk
  have := h.red hl
  have := r u
  have := r i
  have := r j
  have := r k
  have := r l
  obtain ⟨le,eq⟩ := countFour R u i j k l
  rw [extCount h hi,extCount h hj,extCount h hk,extCount h hl,sizeB h] at le eq
  unfold perimeter at le eq
  exact ⟨eq (by omega),by omega⟩
