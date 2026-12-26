import OddRadix

/-!
For a dyadic modulus, avoiding four-term progressions in the two
windows forces opposite binary preferences at every depth. The
priority rankings of the two windows were arbitrary permutations.
-/
namespace Erdos195.RadixRigidity
open Erdos195.OddRadix

variable {t p q : Int → Nat} {m D : Int}

theorem unequal {W : Int → Prop} (f : Priority t W m p) (hm : 0 < m)
    (x v : Int) (hv : v%m ≠ 0) : p ((x+v)%m) ≠ p (x%m) := by
  intro e
  have eq := f.sep _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm) e
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show x+v-x=v by omega] at eq
  exact hv eq

/-- A modular four-term progression in p can be realized in the first window.
    Choose a short signed representative of the step. -/
theorem internal (f : Blocks t m D p q) (x v : Int)
    (h₀ : p (x%m) < p ((x+v)%m))
    (h₁ : p ((x+v)%m) < p ((x+2*v)%m))
    (h₂ : p ((x+2*v)%m) < p ((x+3*v)%m)) : Witness t := by
  have m0 := f.pos
  have d0 := f.space
  let b := (x+v)%m-2*m
  have bb : -2*m ≤ b ∧ b < -m := by
    have := Int.emod_nonneg (x+v) (by omega : m ≠ 0)
    have := Int.emod_lt_of_pos (x+v) m0
    unfold b
    omega
  have bm : b%m=(x+v)%m := by
    unfold b
    rw [Int.sub_emod,Int.mul_emod_left,Int.sub_zero,Int.emod_emod,Int.emod_emod]
  have small : ∃ s : Int, -m ≤ 2*s ∧ 2*s ≤ m ∧ s%m=v%m := by
    have := Int.emod_nonneg v (by omega : m ≠ 0)
    have := Int.emod_lt_of_pos v m0
    by_cases e : 2*(v%m) ≤ m
    · exact ⟨v%m,by omega,e,Int.emod_emod v m⟩
    · refine ⟨v%m-m,by omega,by omega,?_⟩
      rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod,Int.emod_emod]
  obtain ⟨s,s₀,s₁,sm⟩ := small
  have am : (b-s)%m=x%m := by rw [sub_mod bm sm,show x+v-v=x by omega]
  have cm : (b+s)%m=(x+2*v)%m := by rw [add_mod bm sm,show x+v+v=x+2*v by omega]
  have dm : (b+s+s)%m=(x+3*v)%m := by rw [add_mod cm sm,show x+2*v+v=x+3*v by omega]
  have ha : A m D (b-s) := by unfold A; omega
  have hb : A m D b := by unfold A; omega
  have hc : A m D (b+s) := by unfold A; omega
  have hd : A m D (b+s+s) := by unfold A; omega
  have ab := f.left.sort _ _ ha hb (by rw [am,bm]; exact h₀)
  exact ⟨b-s,b,b+s,b+s+s,fun h => Nat.lt_irrefl _ (h ▸ ab),by omega,by omega,
    ab,f.left.sort _ _ hb hc (by rw [bm,cm]; exact h₁),
    f.left.sort _ _ hc hd (by rw [cm,dm]; exact h₂)⟩

/-- An ascent in p implies a descent two places later in q. -/
theorem flip (f : Blocks t m D p q) (no : ¬ Witness t) (x v : Int)
    (h : p (x%m) < p ((x+v)%m)) :
    q ((x+3*v)%m) < q ((x+2*v)%m) := by
  have hv : v%m ≠ 0 := by
    intro e
    rw [Int.add_emod x v m,e,Int.add_zero,Int.emod_emod] at h
    omega
  have ne := unequal f.right f.pos (x+2*v) v hv
  rw [show x+2*v+v=x+3*v by omega] at ne
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · exact a
  apply False.elim
  apply no
  apply bridge f (x+2*v) v
  · rw [show x+2*v-2*v=x by omega,show x+2*v-v=x+v by omega]
    exact h
  · rw [show x+2*v+v=x+3*v by omega]
    exact a

theorem advance (f : Blocks t m D p q) (no : ¬ Witness t) (x v : Int)
    (h : p (x%m) < p ((x+v)%m)) :
    p ((x+4*v)%m) < p ((x+5*v)%m) := by
  have hv : v%m ≠ 0 := by
    intro e
    rw [Int.add_emod x v m,e,Int.add_zero,Int.emod_emod] at h
    omega
  have ne := unequal f.left f.pos (x+4*v) v hv
  rw [show x+4*v+v=x+5*v by omega] at ne
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · apply False.elim
    apply no
    apply bridge f (x+3*v) (-v)
    · rw [show x+3*v-2*(-v)=x+5*v by omega,show x+3*v-(-v)=x+4*v by omega]
      exact a
    · rw [show x+3*v+(-v)=x+2*v by omega]
      exact flip f no x v h
  · exact a

theorem no_three (f : Blocks t m D p q) (no : ¬ Witness t) (x v : Int)
    (h₀ : p (x%m) < p ((x+v)%m))
    (h₁ : p ((x+v)%m) < p ((x+2*v)%m)) : False := by
  have hv : v%m ≠ 0 := by
    intro e
    rw [Int.add_emod x v m,e,Int.add_zero,Int.emod_emod] at h₀
    omega
  have h₂ := advance f no x v h₀
  have h₃ := advance f no (x+v) v (by rw [show x+v+v=x+2*v by omega]; exact h₁)
  rw [show x+v+4*v=x+5*v by omega,show x+v+5*v=x+6*v by omega] at h₃
  have h₄ := advance f no (x+4*v) v (by rw [show x+4*v+v=x+5*v by omega]; exact h₂)
  rw [show x+4*v+4*v=x+8*v by omega,show x+4*v+5*v=x+9*v by omega] at h₄
  have h₅ := advance f no (x+5*v) v (by rw [show x+5*v+v=x+6*v by omega]; exact h₃)
  rw [show x+5*v+4*v=x+9*v by omega,show x+5*v+5*v=x+10*v by omega] at h₅
  have a : p ((x+7*v)%m) < p ((x+6*v)%m) := by
    have ne := unequal f.left f.pos (x+6*v) v hv
    rw [show x+6*v+v=x+7*v by omega] at ne
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact h
    apply False.elim
    apply no
    apply internal f (x+4*v) v <;>
      simp only [show x+4*v+v=x+5*v by omega,show x+4*v+2*v=x+6*v by omega,
        show x+4*v+3*v=x+7*v by omega] <;> assumption
  have b : p ((x+8*v)%m) < p ((x+7*v)%m) := by
    have ne := unequal f.left f.pos (x+7*v) v hv
    rw [show x+7*v+v=x+8*v by omega] at ne
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact h
    apply False.elim
    apply no
    apply internal f (x+7*v) v <;>
      simp only [show x+7*v+v=x+8*v by omega,show x+7*v+2*v=x+9*v by omega,
        show x+7*v+3*v=x+10*v by omega] <;> assumption
  have c := flip f no (x+7*v) (-v) (by rw [show x+7*v+(-v)=x+6*v by omega]; exact a)
  have d := flip f no (x+8*v) (-v) (by rw [show x+8*v+(-v)=x+7*v by omega]; exact b)
  have e := flip f no x (2*v) (Nat.lt_trans h₀ h₁)
  rw [show x+7*v+3*(-v)=x+4*v by omega,show x+7*v+2*(-v)=x+5*v by omega] at c
  rw [show x+8*v+3*(-v)=x+5*v by omega,show x+8*v+2*(-v)=x+6*v by omega] at d
  rw [show 3*(2*v)=6*v by omega,show 2*(2*v)=4*v by omega] at e
  exact Nat.lt_asymm e (Nat.lt_trans c d)

/-- Solve an odd-step congruence by lifting one bit at a time. -/
theorem span (n : Nat) (v a : Int) (hv : v%2=1) :
    ∃ b : Nat, ∃ c : Int, (b : Int)*v = a+2^n*c := by
  induction n with
  | zero => exact ⟨0,-a,by simp; omega⟩
  | succ n ih =>
    obtain ⟨b,c,h⟩ := ih
    by_cases e : c%2=0
    · refine ⟨b,c/2,?_⟩
      rw [Int.pow_succ,Int.mul_assoc,show 2*(c/2)=c by omega,h]
    · refine ⟨b+2^n,(c+v)/2,?_⟩
      rw [Int.pow_succ,Int.mul_assoc,show 2*((c+v)/2)=c+v by omega]
      have eq : ((b+2^n : Nat) : Int) = (b : Int)+2^n := by simp
      rw [eq,Int.add_mul,h,Int.mul_add]
      omega

structure Clean (P : Int → Nat) : Prop where
  diff : ∀ x v, v%2=1 → P (x+v) ≠ P x
  triple : ∀ x v, P x < P (x+v) → P (x+v) < P (x+2*v) → False

theorem alternate {P : Int → Nat} (f : Clean P) (x v : Int) (hv : v%2=1)
    (h : P x < P (x+v)) : P (x+2*v) < P (x+2*v+v) := by
  have a := f.diff (x+v) v hv
  rw [show x+v+v=x+2*v by omega] at a
  have b := f.diff (x+2*v) v hv
  rcases Nat.lt_or_gt_of_ne a with e|e
  · rcases Nat.lt_or_gt_of_ne b with w|w
    · apply False.elim
      apply f.triple (x+2*v+v) (-v)
      · rw [show x+2*v+v+(-v)=x+2*v by omega]
        exact w
      · rw [show x+2*v+v+(-v)=x+2*v by omega,show x+2*v+v+2*(-v)=x+v by omega]
        exact e
    · exact w
  · exact False.elim (f.triple x v h e)

theorem jump {P : Int → Nat} (f : Clean P) (x v : Int) (hv : v%2=1)
    (h : P x < P (x+v)) (k : Nat) :
    P (x+2*((k : Int)*v)) < P (x+2*((k : Int)*v)+v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : x+2*((k.succ : Int)*v) = x+2*((k : Int)*v)+2*v := by
      rw [show (k.succ : Int)=(k : Int)+1 by omega,Int.add_mul,Int.one_mul]
      omega
    rw [e]
    exact alternate f _ _ hv ih

theorem same_bit {P : Int → Nat} (f : Clean P)
    (n : Nat) (period : ∀ x c : Int, P (x+2^n*c) = P x) :
    ∃ bit : Int, 0 ≤ bit ∧ bit ≤ 1 ∧
      ∀ y z : Int, y%2 = bit → z%2 ≠ bit → P y < P z := by
  obtain ⟨x,hx⟩ := least P
  refine ⟨x%2,by omega,by omega,?_⟩
  intro y z hy hz
  let v := z-y
  have hv : v%2=1 := by unfold v; omega
  have a : P x < P (x+v) := by
    have := hx (x+v)
    have := f.diff x v hv
    omega
  obtain ⟨k,c,hk⟩ := span n v ((y-x)/2) hv
  have b := jump f x v hv a k
  have e : x+2*((k : Int)*v) = y+2^n*(2*c) := by
    rw [Int.mul_left_comm (2^n : Int) 2 c]
    omega
  rw [e,show y+2^n*(2*c)+v=z+2^n*(2*c) by unfold v; omega,
    period,period] at b
  exact b

theorem odd_step (s v : Int) (n : Nat) (hs : s ≠ 0)
    (hm : m=s*2^(n+1)) (hv : v%2=1) : (s*v)%m ≠ 0 := by
  intro eq
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero eq
  rw [hm,Int.mul_assoc] at hz
  have e := Int.eq_of_mul_eq_mul_left hs hz
  rw [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm (2^n : Int) 2 z] at e
  omega

/-- For m = s times a power of two greater than one, restrict to any class modulo s.
    The priority p has a preferred parity on the normalized coordinates
    of this class. The priority q has the opposite preference. -/
theorem rigidity (f : Blocks t m D p q) (no : ¬ Witness t)
    (s r : Int) (n : Nat) (hs : 0 < s) (hm : m=s*2^(n+1)) :
    ∃ bit : Int, 0 ≤ bit ∧ bit ≤ 1 ∧ ∀ y z : Int, y%2=bit → z%2≠bit →
      p ((r+s*y)%m) < p ((r+s*z)%m) ∧ q ((r+s*z)%m) < q ((r+s*y)%m) := by
  let P := fun x : Int => p ((r+s*x)%m)
  have clean : Clean P := by
    constructor
    · intro x v hv
      have a := unequal f.left f.pos (r+s*x) (s*v) (odd_step s v n (by omega) hm hv)
      unfold P
      rw [Int.mul_add,← Int.add_assoc]
      exact a
    · intro x v h g
      apply no_three f no (r+s*x) (s*v)
      · unfold P at h
        rw [Int.mul_add,← Int.add_assoc] at h
        exact h
      · unfold P at g
        rw [Int.mul_add,← Int.add_assoc,Int.mul_add,Int.mul_left_comm s 2 v,
          ← Int.add_assoc] at g
        exact g
  have period (x c : Int) : P (x+2^(n+1)*c)=P x := by
    unfold P
    rw [Int.mul_add,← Int.add_assoc,← Int.mul_assoc s (2^(n+1)),← hm,
      Int.add_mul_emod_self_left]
  obtain ⟨bit,b0,b1,bp⟩ := same_bit clean (n+1) period
  refine ⟨bit,b0,b1,?_⟩
  intro y z hy hz
  refine ⟨bp y z hy hz,?_⟩
  have a := bp (3*y-2*z) (2*y-z) (by omega) (by omega)
  let x := r+s*y
  let v := s*(z-y)
  have e : x-2*v=r+s*(3*y-2*z) := by
    unfold x v
    rw [Int.mul_sub s z y,Int.mul_sub s (3*y) (2*z),Int.mul_left_comm s 3 y,Int.mul_left_comm s 2 z]
    omega
  have e' : x-v=r+s*(2*y-z) := by
    unfold x v
    rw [Int.mul_sub,Int.mul_sub,Int.mul_left_comm s 2 y]
    omega
  have e'' : x+v=r+s*z := by unfold x v; rw [Int.mul_sub]; omega
  have h : p ((x-2*v)%m) < p ((x-2*v+v)%m) := by
    rw [show x-2*v+v=x-v by omega,e,e']
    exact a
  have g := flip f no (x-2*v) v h
  rw [show x-2*v+3*v=x+v by omega,show x-2*v+2*v=x by omega,e''] at g
  exact g

#print axioms no_three
#print axioms rigidity
end Erdos195.RadixRigidity
