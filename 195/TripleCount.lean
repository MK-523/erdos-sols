import ThreeBlocks

/-!
If three ordered windows avoid four-term progressions, the last two
contain quadratically many distinct ordered triples. Pairs (k,r) index
the forcing subprogressions. The absolute step recovers k, and the
first point modulo k recovers r.
-/
namespace Erdos195.TripleCount
open Erdos195.ThreeBlocks

def L (n x : Int) : Prop := -4*n ≤ x ∧ x < 0
def R (n x : Int) : Prop := n ≤ x ∧ x < 6*n

structure Frame (t : Int → Nat) (n : Int) : Prop where
  inj : Distinct t
  avoid : ¬ Witness t
  ab : Before t (A n) (L n)
  bc : Before t (L n) (R n)

structure Range (n k r : Int) : Prop where
  pos : 0 < k
  lower : n ≤ 6*k
  upper : 5*k ≤ n
  lo : 0 ≤ r
  hi : r < k

abbrev Triple := Int × Int × Int

def Mono (u v w : Nat) : Prop := (u < v ∧ v < w) ∨ (u > v ∧ v > w)

def Ordered (t : Int → Nat) (n : Int) (p : Triple) : Prop :=
  let (x,y,z) := p
  x < y ∧ x+z=2*y ∧ Mono (t x) (t y) (t z) ∧
    ((L n x ∧ L n y ∧ L n z) ∨ (R n x ∧ R n y ∧ R n z))

def Gap (k d : Int) : Prop :=
  d=k ∨ d=2*k ∨ d=3*k ∨ d=6*k ∨ d=9*k

def Tagged (k r : Int) (p : Triple) : Prop :=
  p.1 % k = r ∧ Gap k (p.2.1 - p.1)

def point (k r z : Int) : Int := r+k*z

theorem bounds {n k r : Int} (h : Range n k r) (a b z : Int)
    (ha : a ≤ z) (hb : z ≤ b) :
    r+k*a ≤ point k r z ∧ point k r z ≤ r+k*b := by
  have := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt h.pos)
  have := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt h.pos)
  unfold point
  omega

theorem left {n k r : Int} (h : Range n k r) (z : Int) (hz : LeftWindow z) :
    L n (point k r z) := by
  obtain ⟨a,b⟩ := bounds h (-20) (-1) z hz.1 hz.2
  obtain ⟨_,_,_,_,_⟩ := h
  unfold L
  omega

theorem right {n k r : Int} (h : Range n k r) (z : Int) (hz : RightWindow z) :
    R n (point k r z) := by
  obtain ⟨a,b⟩ := bounds h 6 26 z hz.1 hz.2
  obtain ⟨_,_,_,_,_⟩ := h
  unfold R
  omega

theorem first {n k r : Int} (h : Range n k r) (z : Int) (hz : A 5 z) :
    A n (point k r z) := by
  have := bounds h 0 4 z hz.1 (by have := hz.2; omega)
  obtain ⟨_,_,_,_,_⟩ := h
  unfold A
  omega

theorem spacing {n k r : Int} (h : Range n k r) (a b c d : Int)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9)
    (hab : b-a=d) (hbc : c-b=d) :
    point k r a < point k r b ∧
    point k r a + point k r c = 2 * point k r b ∧
    Tagged k r (point k r a, point k r b, point k r c) := by
  have m := Int.mul_pos h.pos (show d > 0 by omega)
  have u : k*b-k*a=k*d := by rw [← Int.mul_sub,hab]
  have v : k*c-k*b=k*d := by rw [← Int.mul_sub,hbc]
  unfold point
  refine ⟨by omega,by omega,?_,?_⟩
  · exact (Int.add_mul_emod_self_left r k a).trans (Int.emod_eq_of_lt h.lo h.hi)
  · change Gap k (r+k*b-(r+k*a))
    unfold Gap
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

theorem forced {n k r : Int} {t : Int → Nat} (f : Frame t n) (h : Range n k r) :
    ∃ p, Ordered t n p ∧ Tagged k r p := by
  apply Classical.byContradiction
  intro bad
  apply f.avoid
  apply affine t r k (by have := h.pos; omega)
  apply nonbinary
  · intro x y e
    exact Int.eq_of_mul_eq_mul_left (by have := h.pos; omega : k ≠ 0)
      (Int.add_left_cancel (f.inj _ _ e))
  · exact fun x y hx hy => f.ab _ _ (first h x hx) (left h y hy)
  · exact fun x y hx hy => f.bc _ _ (left h x hx) (right h y hy)
  · intro x d hx he hd
    have ha := left h (-1-(x+2*d)) (by unfold LeftWindow; omega)
    have hb := left h (-1-(x+d)) (by unfold LeftWindow; omega)
    have hc := left h (-1-x) (by unfold LeftWindow; omega)
    obtain ⟨a,b,c⟩ := spacing h (-1-(x+2*d)) (-1-(x+d)) (-1-x) d hd (by omega) (by omega)
    constructor
    · rintro ⟨u,v⟩
      exact bad ⟨_,⟨a,b,Or.inr ⟨v,u⟩,Or.inl ⟨ha,hb,hc⟩⟩,c⟩
    · rintro ⟨u,v⟩
      exact bad ⟨_,⟨a,b,Or.inl ⟨v,u⟩,Or.inl ⟨ha,hb,hc⟩⟩,c⟩
  · intro x d hx he hd
    have ha := right h (6+x) (by unfold RightWindow; omega)
    have hb := right h (6+(x+d)) (by unfold RightWindow; omega)
    have hc := right h (6+(x+2*d)) (by unfold RightWindow; omega)
    obtain ⟨a,b,c⟩ := spacing h (6+x) (6+(x+d)) (6+(x+2*d)) d hd (by omega) (by omega)
    constructor
    · rintro ⟨u,v⟩
      exact bad ⟨_,⟨a,b,Or.inl ⟨u,v⟩,Or.inr ⟨ha,hb,hc⟩⟩,c⟩
    · rintro ⟨u,v⟩
      exact bad ⟨_,⟨a,b,Or.inr ⟨u,v⟩,Or.inr ⟨ha,hb,hc⟩⟩,c⟩


/-- The absolute step belongs to disjoint sets as k varies. -/
theorem recover {n k r k' r' : Int} {p : Triple}
    (h : Range n k r) (h' : Range n k' r')
    (a : Tagged k r p) (b : Tagged k' r' p) : k=k' ∧ r=r' := by
  have kl := h.lower
  have ku := h.upper
  have kl' := h'.lower
  have ku' := h'.upper
  have kp := h.pos
  have kp' := h'.pos
  obtain ⟨a0,a1⟩ := a
  obtain ⟨b0,b1⟩ := b
  have e : k=k' := by
    unfold Gap at a1 b1
    omega
  subst k'
  exact ⟨rfl,a0.symm.trans b0⟩

def width (n : Int) : Nat := (n/5 - (n+5)/6 + 1).toNat
def height (n : Int) : Nat := ((n+5)/6).toNat

abbrev Grid (n : Int) := Fin (width n) × Fin (height n)
def stride {n : Int} (i : Grid n) : Int := (n+5)/6 + i.1.val
def shift {n : Int} (i : Grid n) : Int := i.2.val

theorem valid {n : Int} (hn : n ≥ 1) (i : Grid n) :
    Range n (stride i) (shift i) := by
  have a := i.1.isLt
  have b := i.2.isLt
  unfold width at a
  unfold height at b
  unfold stride shift
  constructor <;> omega

/-- The rectangular grid injects into the set of triples in the two windows. -/
theorem many {n : Int} {t : Int → Nat} (hn : n ≥ 1) (f : Frame t n) :
    ∃ F : Grid n → Triple, Function.Injective F ∧ ∀ i, Ordered t n (F i) := by
  let P := fun i => forced f (valid hn i)
  let F := fun i => Classical.choose (P i)
  have hs (i : Grid n) : Ordered t n (F i) ∧ Tagged (stride i) (shift i) (F i) :=
    Classical.choose_spec (P i)
  refine ⟨F,?_,fun i => (hs i).1⟩
  intro i j e
  have hi := (hs i).2
  rw [e] at hi
  obtain ⟨a,b⟩ := recover (valid hn i) (valid hn j) hi (hs j).2
  unfold stride at a
  unfold shift at b
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- A uniform quadratic lower bound for the size of the indexing grid. -/
theorem size {n : Int} (hn : n ≥ 38) :
    n*n ≤ 360 * (width n : Int) * (height n : Int) := by
  have h₁ : n ≤ 60 * (width n : Int) := by unfold width; omega
  have h₂ : n ≤ 6 * (height n : Int) := by unfold height; omega
  have h := Int.mul_le_mul h₁ h₂ (by omega) (by omega)
  rw [Int.mul_left_comm (60 * (width n : Int)) 6, ← Int.mul_assoc 6,
    ← Int.mul_assoc 6] at h
  exact h

#print axioms many
#print axioms size
end Erdos195.TripleCount
