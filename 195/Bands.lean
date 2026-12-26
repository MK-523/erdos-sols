import ScaleOrder

/-!
An integer-valued band number for a two-sided restriction on gaps.
The final order sorts by band number and then reverses binary digits.
-/
namespace Erdos195.Bands
open Erdos195.ScaleOrder

def label (s x : Int) : Int :=
  if 26*x < 34*s then 8*s else
  if 26*x < 45*s then 32*s+1 else
  if 26*x < 59*s then 120*s else 104*s+1

noncomputable def value (x : Int) : Int :=
  if h : 0 < x then label (Classical.choose (cover x.toNat x h (by omega))) x else 0

noncomputable def width (x : Int) : Nat := (value (mag x)).toNat

theorem here {s x : Int} (h : Scale s) (a : s ≤ x) (b : x < 3*s) :
    value x = label s x := by
  have := h.pos
  have hx : 0<x := by omega
  unfold value
  rw [dif_pos hx]
  let proof := cover x.toNat x hx (by omega)
  have v := Classical.choose_spec proof
  have := h.sep v.1
  have eq : Classical.choose proof = s := by omega
  exact congrArg (fun z => label z x) eq

theorem bounds (x : Int) (n : 0 ≤ x) : 6*x ≤ value x ∧ value x ≤ 72*x := by
  by_cases e : x=0
  · subst x
    simp [value]
  obtain ⟨s,h,a,b⟩ := cover x.toNat x (by omega) (by omega)
  rw [here h a b]
  unfold label
  omega

theorem big (x : Int) : 2*x.natAbs ≤ width x := by
  have := bounds _ (mag_nonneg x)
  unfold width mag at *
  omega

theorem locate2 {s x : Int} (h : Scale s) (a : s ≤ x) (b : x < 9*s) :
    value x = if x < 3*s then label s x else label (3*s) x := by
  split
  · exact here h a (by omega)
  · exact here h.next (by omega) (by omega)

theorem locate3 {s x : Int} (h : Scale s) (a : s ≤ x) (b : x < 27*s) :
    value x = if x < 9*s then (if x < 3*s then label s x else label (3*s) x)
                else label (9*s) x := by
  split
  · exact locate2 h a (by omega)
  · rw [here h.next.next (by omega) (by omega)]
    rw [show 3*(3*s) = 9*s by omega]

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem drop {b c d : Int} (hb : 0 < b) (hc : 7*b ≤ 4*c)
    (gc : 4*c ≤ 9*b) (hd : d=2*c-b) :
    value c < value b ∨ value d < value c := by
  obtain ⟨s,h,a,r⟩ := cover b.toNat b hb (by omega)
  rw [here h a r,locate2 h (show s ≤ c by omega) (by omega),
    locate3 h (show s ≤ d by omega) (by omega)]
  unfold label
  omega

/-- A short interval intersects at most two adjacent bands. -/
theorem near (l : Int) (hl : 0 < l) :
    ∃ u v : Nat, u%2 ≠ v%2 ∧
      ∀ x : Int, l ≤ mag x → 10*mag x ≤ 13*l → width x = u ∨ width x = v := by
  obtain ⟨s,h,a,b⟩ := cover l.toNat l hl (by omega)
  have t := h.pos
  by_cases f : 26*l < 34*s
  · refine ⟨(8*s).toNat,(32*s+1).toNat,by omega,?_⟩
    intro x p q
    unfold width
    rw [here h (by omega) (by omega)]
    unfold label
    omega
  by_cases g : 26*l < 45*s
  · refine ⟨(32*s+1).toNat,(120*s).toNat,by omega,?_⟩
    intro x p q
    unfold width
    rw [here h (by omega) (by omega)]
    unfold label
    omega
  by_cases j : 26*l < 59*s
  · refine ⟨(120*s).toNat,(104*s+1).toNat,by omega,?_⟩
    intro x p q
    unfold width
    rw [here h (by omega) (by omega)]
    unfold label
    omega
  refine ⟨(104*s+1).toNat,(24*s).toNat,by omega,?_⟩
  intro x p q
  unfold width
  rw [locate2 h (by omega) (by omega)]
  unfold label
  omega

def Top (a b c d : Int) : Int := max (max (mag a) (mag b)) (max (mag c) (mag d))

theorem thin {a b c d : Int} (ne : a ≠ b) (ac : a+c = 2*b) (bd : b+d = 2*c)
    (hi : 13*mag (b-a) ≤ Top a b c d) :
    ∃ u v : Nat, u%2 ≠ v%2 ∧ (width a=u ∨ width a=v) ∧ (width b=u ∨ width b=v) ∧
      (width c=u ∨ width c=v) ∧ (width d=u ∨ width d=v) := by
  let l := Top a b c d - 3*mag (b-a)
  have h : 0 < l ∧ l ≤ mag a ∧ l ≤ mag b ∧ l ≤ mag c ∧ l ≤ mag d ∧
      10*mag a ≤ 13*l ∧ 10*mag b ≤ 13*l ∧ 10*mag c ≤ 13*l ∧ 10*mag d ≤ 13*l := by
    unfold l Top mag at *
    omega
  obtain ⟨hl,u₁,u₂,u₃,u₄,v₁,v₂,v₃,v₄⟩ := h
  obtain ⟨u,v,o,p⟩ := near l hl
  exact ⟨u,v,o,p a u₁ v₁,p b u₂ v₂,p c u₃ v₃,p d u₄ v₄⟩

theorem order {x y : Int} (l : width x ≤ width y) : value (mag x) ≤ value (mag y) := by
  have := mag_nonneg y
  have := bounds _ (mag_nonneg y)
  unfold width at l
  omega

theorem starts {a b c d : Int} (ne : a ≠ b) (ac : a+c = 2*b) (bd : b+d = 2*c)
    (bc : width b ≤ width c) (cd : width c ≤ width d) : mag (b-a) < 5*mag a := by
  apply Int.lt_of_not_ge
  intro h
  have q : 0 < mag b ∧ 7*mag b ≤ 4*mag c ∧ 4*mag c ≤ 9*mag b ∧
      mag d=2*mag c-mag b := by unfold mag at *; omega
  have := order bc
  have := order cd
  rcases drop q.1 q.2.1 q.2.2.1 q.2.2.2 with e|e <;> omega

theorem pair {x y : Int} (l : width x ≤ width y) : mag (y-x) ≤ 13 * mag y := by
  have u := order l
  have := bounds _ (mag_nonneg x)
  have := bounds _ (mag_nonneg y)
  have m : mag (y-x) ≤ mag x + mag y := by unfold mag; omega
  omega

#print axioms drop
#print axioms thin
#print axioms starts
#print axioms pair
end Erdos195.Bands
