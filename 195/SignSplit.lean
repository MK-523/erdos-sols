import Std

/-!
A sufficient condition excluding every ordered four-term progression
with odd common difference in the integers. The nonnegative evens and
negative odds have priority within a factor of three in absolute value.
-/
namespace Erdos195

def early (x : Int) : Prop :=
  (0 ≤ x ∧ x % 2 = 0) ∨ (x < 0 ∧ x % 2 = 1)

def radius (x : Int) : Int := if x ≥ 0 then x else -x

def blocks (x y : Int) : Prop :=
  ¬ early x ∧ early y ∧ radius y ≤ 3 * radius x

theorem inversion (a b c d : Int) (h : a+c=2*b) (g : b+d=2*c)
    (odd : (b-a)%2=1) :
    blocks a b ∨ blocks a c ∨ blocks a d ∨ blocks b c ∨ blocks b d ∨ blocks c d := by
  have hab : a%2+b%2=1 := by omega
  have hac : c%2=a%2 := by omega
  have hbd : d%2=b%2 := by omega
  have cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  unfold blocks early radius
  by_cases s : a ≥ 0 <;> by_cases t : b ≥ 0 <;>
    by_cases u : c ≥ 0 <;> by_cases v : d ≥ 0 <;>
      rcases cases with ha|ha <;>
      simp [s, t, u, v, hac, hbd, ha, show b % 2 = 1 - a % 2 by omega] <;> omega

def Priority (rank : Int → Nat) : Prop :=
  ∀ x y, blocks x y → rank y < rank x

theorem odd_avoidance (rank : Int → Nat) (hp : Priority rank)
    (a b c d : Int) (h : a+c=2*b) (g : b+d=2*c) (odd : (b-a)%2=1)
    (hab : rank a < rank b) (hbc : rank b < rank c) (hcd : rank c < rank d) : False := by
  rcases inversion a b c d h g odd with e|e|e|e|e|e <;>
    have := hp _ _ e <;> omega

#print axioms inversion
#print axioms odd_avoidance
end Erdos195
