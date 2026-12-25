import JointComplete
import Explicit1189
import SharedFormula

/-! # Erdős 1189, minimum of the largest modulus

This entry point unifies the three-operation expression, the exact finite
minimum and the asymptotic. The expression below is concrete syntax, built
independently of k. Evaluation is a mathematical specification. Even modest
inputs exceed practical storage. -/

namespace E1189
open Filter Topology

/-- The input leaf is k. Internal nodes are truncated subtraction,
floor division, and exponentiation with base two. -/
def minimumTree : E1189.Pure.Tree := Build.Core.formula.t

theorem minimumTree_valid : minimumTree.valid :=
  Build.Core.formula.ok

theorem minimumTree_eval : minimumTree.eval = straight :=
  Build.Core.formula.eval

theorem minimumTree_spec (k n : ℕ) :
    IsLeast (Largest k) n ↔ 5 ≤ k ∧ n = minimumTree.eval k := by
  rw [minimumTree_eval]
  exact straight_spec k n

theorem minimumTree_limit :
    Tendsto (fun k : ℕ => (minimumTree.eval k : ℝ) / k)
      atTop (𝓝 (1 / (1 - Real.log 2))) :=
  any_minimum _ (fun k hk => (minimumTree_spec k _).mpr ⟨hk,rfl⟩)

/-- The same explicit expression works for all admissible sizes and attains
the sharp limit. Every denominator is positive, even on smaller inputs. -/
theorem minimum_result :
    minimumTree.valid ∧
    (∀ k n, IsLeast (Largest k) n ↔ 5 ≤ k ∧ n = minimumTree.eval k) ∧
    Tendsto (fun k : ℕ => (minimumTree.eval k : ℝ) / k)
      atTop (𝓝 (1 / (1 - Real.log 2))) :=
  ⟨minimumTree_valid, minimumTree_spec, minimumTree_limit⟩

#print axioms minimumTree_eval
#print axioms minimum_result
#print axioms problem1189_minimum
#print axioms full_interval

end E1189
