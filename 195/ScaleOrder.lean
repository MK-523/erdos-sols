import Std

/-!
A four-phase order with linear growth of ranks.
A progression in rank order must be small relative to all four magnitudes.
-/
namespace Erdos195.ScaleOrder
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

inductive Scale : Int → Prop
  | one : Scale 1
  | next {s} (h : Scale s) : Scale (3*s)

theorem Scale.pos {s : Int} (h : Scale s) : 0 < s := by
  induction h <;> omega

theorem Scale.sep {s t : Int} (h : Scale s) (g : Scale t) :
    s=t ∨ 3*s ≤ t ∨ 3*t ≤ s := by
  induction h generalizing t with
  | one => cases g with
    | one => omega
    | next g => have := g.pos; omega
  | @next s h ih =>
    cases g with
    | one => have := h.pos; omega
    | @next t g => have := ih g; omega

theorem cover (n : Nat) (x : Int) (hx : 0 < x) (hn : x ≤ n) :
    ∃ s, Scale s ∧ s ≤ x ∧ x < 3*s := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases l : x<3
    · exact ⟨1,.one,by omega,l⟩
    obtain ⟨s,h,a,b⟩ := ih (x/3) (by omega) (by omega)
    exact ⟨3*s,.next h,by omega,by omega⟩

def localWeight (s x : Int) : Int :=
  if 26*x < 34*s then 3 else
  if 26*x < 45*s then 7 else
  if 26*x < 59*s then 25 else 16

noncomputable def weight (x : Int) : Int :=
  if h : 0 < x then localWeight (Classical.choose (cover x.toNat x h (by omega))) x else 3

theorem locate {s x : Int} (h : Scale s) (a : s ≤ x) (b : x < 3*s) :
    weight x = localWeight s x := by
  have := h.pos
  have hx : 0<x := by omega
  unfold weight
  rw [dif_pos hx]
  let proof := cover x.toNat x hx (by omega)
  have v := Classical.choose_spec proof
  have := h.sep v.1
  have eq : Classical.choose proof = s := by omega
  exact congrArg (fun z => localWeight z x) eq

theorem choices (x : Int) : weight x=3 ∨ weight x=7 ∨ weight x=25 ∨ weight x=16 := by
  unfold weight
  split
  · unfold localWeight; omega
  · omega

def Window (s x w : Int) : Prop :=
     (26*x<34*s ∧ w=3)
    ∨ (34*s≤26*x ∧ 26*x<45*s ∧ w=7)
    ∨ (45*s≤26*x ∧ 26*x<59*s ∧ w=25)
    ∨ (59*s≤26*x ∧ 26*x<78*s ∧ w=16)
    ∨ (78*s≤26*x ∧ 26*x<102*s ∧ w=3)
    ∨ (102*s≤26*x ∧ 26*x<135*s ∧ w=7)
    ∨ (135*s≤26*x ∧ 26*x<177*s ∧ w=25)
    ∨ (177*s≤26*x ∧ 26*x<234*s ∧ w=16)
    ∨ (234*s≤26*x ∧ 26*x<306*s ∧ w=3)
    ∨ (306*s≤26*x ∧ 26*x<405*s ∧ w=7)
    ∨ (405*s≤26*x ∧ 26*x<531*s ∧ w=25)
    ∨ (531*s≤26*x ∧ w=16)

theorem window {s x : Int} (h : Scale s) (a : s ≤ x) (b : x < 27*s) :
    Window s x (weight x) := by
  unfold Window
  by_cases l : x<3*s
  · rw [locate h a l]
    unfold localWeight; omega
  by_cases u : x<9*s
  · rw [locate h.next (by omega) (by omega)]
    unfold localWeight; omega
  rw [locate h.next.next (by omega) (by omega)]
  unfold localWeight; omega

theorem phase (s b c d x y z : Int)
    (hb : s ≤ b) (gb : b < 3*s)
    (hc : 7*b ≤ 4*c) (gc : 4*c ≤ 9*b) (hd : d=2*c-b)
    (X : Window s b x) (Y : Window s c y) (Z : Window s d z) :
    9*y < 4*x ∨ 14*z < 9*y := by
  unfold Window at X Y Z
  omega

noncomputable def cost (x : Int) : Int := weight x * x

theorem cost_bounds (x : Int) (hx : 0 ≤ x) : 3*x ≤ cost x ∧ cost x ≤ 25*x := by
  unfold cost
  rcases choices x with a|a|a|a <;> rw [a] <;> omega

theorem cost_drop {b c d : Int} (hb : 0 < b) (hc : 7*b ≤ 4*c)
    (gc : 4*c ≤ 9*b) (hd : d=2*c-b) :
    cost c < cost b ∨ cost d < cost c := by
  obtain ⟨s,h,a,r⟩ := cover b.toNat b hb (by omega)
  have t := phase s b c d _ _ _ a r hc gc hd
    (window h a (by omega))
    (window h (by omega) (by omega))
    (window h (by omega) (by omega))
  unfold cost
  rcases t with u|u
  · left
    rcases choices c with y|y|y|y <;> rcases choices b with x|x|x|x <;>
      rw [y,x] at u ⊢ <;> omega
  · right
    rcases choices d with z|z|z|z <;> rcases choices c with y|y|y|y <;>
      rw [z,y] at u ⊢ <;> omega

def mag (x : Int) := if x < 0 then -x else x

theorem mag_nonneg (x : Int) : 0 ≤ mag x := by unfold mag; omega

noncomputable def rank (x : Int) : Nat :=
  (64*cost (mag x) + 2*weight (mag x) + if x < 0 then 0 else 1).toNat

theorem rank_inj : Function.Injective rank := by
  intro x y e
  unfold rank at e
  have bx := cost_bounds _ (mag_nonneg x)
  have by' := cost_bounds _ (mag_nonneg y)
  have nx := mag_nonneg x
  have ny := mag_nonneg y
  have eq : cost (mag x) = cost (mag y) ∧ weight (mag x) = weight (mag y) ∧
      (x < 0 ↔ y < 0) := by
    have := choices (mag x)
    have := choices (mag y)
    omega
  obtain ⟨c,w,g⟩ := eq
  unfold cost at c
  rw [← w] at c
  have a : mag x = mag y := by
    rcases choices (mag x) with h|h|h|h <;> rw [h] at c <;> omega
  unfold mag at a
  omega

theorem rank_bounds (x : Int) : 192*mag x ≤ rank x ∧ (rank x : Int) ≤ 1600*mag x+51 := by
  have := cost_bounds _ (mag_nonneg x)
  have := choices (mag x)
  have := mag_nonneg x
  unfold rank
  omega

theorem cost_mono {x y : Int} (h : rank x < rank y) :
    cost (mag x) ≤ cost (mag y) := by
  have := choices (mag x)
  have := choices (mag y)
  have := cost_bounds _ (mag_nonneg y)
  have := mag_nonneg y
  unfold rank at h
  omega

/-- A small first term forces an inversion among the remaining terms. -/
theorem small_start (a b c d : Int) (hb : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (bc : rank b < rank c) (cd : rank c < rank d) :
    mag b < 4*mag a := by
  apply Int.lt_of_not_ge
  intro u
  have abc : 0 < mag b ∧ 7*mag b ≤ 4*mag c ∧ 4*mag c ≤ 9*mag b ∧
      mag d=2*mag c-mag b := by unfold mag at *; omega
  have := cost_mono bc
  have := cost_mono cd
  rcases cost_drop abc.1 abc.2.1 abc.2.2.1 abc.2.2.2 with e|e <;> omega

theorem adjacent {x y : Int} (lt : rank x < rank y) : 3*mag (y-x) ≤ 28*mag y := by
  have := cost_bounds _ (mag_nonneg x)
  have := cost_bounds _ (mag_nonneg y)
  have := cost_mono lt
  have h : mag (y-x) ≤ mag y + mag x := by unfold mag; omega
  omega

/-- Simultaneous linear bounds on the gap relative to each of the four entries. -/
theorem gap (a b c d : Int) (hb : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : rank a < rank b) (bc : rank b < rank c) (cd : rank c < rank d) :
    mag (b-a) < 5*mag a ∧ 3*mag (b-a) ≤ 28*mag b ∧
      3*mag (b-a) ≤ 28*mag c ∧ 3*mag (b-a) ≤ 28*mag d := by
  have := small_start a b c d hb ac bd bc cd
  have h : mag (b-a) ≤ mag b + mag a := by unfold mag; omega
  exact ⟨by omega,adjacent ab,by rw [show b-a=c-b by omega]; exact adjacent bc,
    by rw [show b-a=d-c by omega]; exact adjacent cd⟩

#print axioms rank_inj
#print axioms rank_bounds
#print axioms gap
end Erdos195.ScaleOrder
