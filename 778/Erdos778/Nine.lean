import Erdos778.Leaves
import Erdos778.Ramsey

namespace Erdos778
open Finset

/-- The exact implication checked at a potential leaf of the K9 tree.
The scale 2^21 covers all target sizes up to and including seven. -/
theorem nine_leaf {r b : Finset (Edge 9)} {k : ℕ}
    (legal : r ∪ b ⊆ boardEdges 9) (apart : Disjoint r b)
    (floor : k = 3 ∨ k ≤ score b)
    (small : potential 21 r (remaining r b) (cliqueTargets 9 (k+1)) < 2^21) :
    ¬ FirstWins 9 1 1 (fun R B => (graphOf B).cliqueNum < (graphOf R).cliqueNum)
      (remaining r b).card false r b := by
  apply potential_leaf legal apart (cliqueTargets_cover 9 (k+1)) small
  rcases floor with rfl | h
  · exact Or.inr ramseyFloor9
  exact Or.inl h

end Erdos778

