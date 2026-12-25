import Density
import Necessity25
import Shape25
import PoolSlack

namespace E1189
open TwentyFive

theorem m25 : leastModulus 25 = 60 :=
  le_antisymm ((exact_minimum 25 (by decide)).2 (lift25 (necessity25 shape25)))
    (HighLow.lower24 (by decide) (exact_minimum 25 (by decide)).1)

/-- The pool loses at least three more positions to proper subcovers.
This strengthens the simple prime exclusion bound for every k ≥ 26. -/
theorem strengthened (k : ℕ) (hk : 26 ≤ k) :
    let x := leastModulus k
    k + 4 + (∑ p ∈ largePrimes x, x/p) ≤ x := by
  let x := leastModulus k
  have hx : x ∈ Largest k := (exact_minimum k (by omega)).1
  have pos := size_lower hx
  have a := HighLow.pool_slack hk hx le_rfl
  have b := pool_size_bound (x:=x) (by omega)
  change k + 4 + (∑ p ∈ largePrimes x, x/p) ≤ x
  omega

#print axioms m25
#print axioms strengthened
end E1189
