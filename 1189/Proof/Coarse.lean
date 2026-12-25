import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
/-! # Small rational certificates for the grid-free bounds

The logarithm estimates in the note follow by bracketing log x by
the partial sum and the partial sum with a tail bound, respectively.
We check the rational endpoints and their consequences here.
The real series, the integrals and the construction are outside this file.
-/

namespace E1189.Coarse
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

def series (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => series y n + 2*y^(2*n+1)/(2*(n:ℚ)+1)

def lo (x : ℚ) := series ((x-1)/(x+1)) 10

def hi (x : ℚ) :=
  let y := (x-1)/(x+1)
  lo x + 2*y^21/(21*(1-y*y))

theorem lowerEndpoints :
    438/1000 < lo (667/430) ∧
    404/1000 < lo (1000/667) ∧
    174/1000 < lo (100/84) ∧
    242/1000 < lo (1000/785) ∧
    162/1000 < lo (785/667) := by
  decide +kernel

theorem upperEndpoints :
    hi (100/43) < 844/1000 ∧
    hi (100/80) < 224/1000 ∧
    hi (666/430) < 438/1000 ∧
    hi (73/43) < 530/1000 := by
  decide +kernel

def capacity : ℚ :=
    (470/1000)*(438/1000)*(174/1000) +
    (498/1000)*(998/1000)*(242/1000+(748/1000)*(162/1000))^2

def reciprocal : ℚ :=
    (1 - ((143/100)*(844/1000)-114/100) +
    (333/1000)*(438/1000)*(404/1000) +
    (498/1000)*(2/10)*((404/1000)^2-(224/1000)^2))/2

theorem margins :
    (748/1000 : ℚ)^2 < 1-438/1000 ∧
    (498/1000 : ℚ) < 255/512 ∧
    (998/1000 : ℚ) < (999/1000)^2 ∧
    101/1000 < capacity ∧
    501/1000 < reciprocal := by
  decide +kernel

#print axioms lowerEndpoints
#print axioms upperEndpoints
#print axioms margins
end E1189.Coarse
