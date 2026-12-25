import SimpleSharperTheorem

/-! # A linear search interval and a universal bound starting at k = 5 -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem bounded_search {x : ℕ} (hk : 5 ≤ k) (b : leastModulus k ≤ x) :
    first k (k+1) (x-(k+1)) = leastModulus k := by
  have trueMin := exact_minimum k hk
  have found := first_spec k (k+1) (x-(k+1)) (fun _ h => size_lower h)
    ⟨leastModulus k,trueMin.1,by omega⟩
  exact le_antisymm (found.2 trueMin.1) (trueMin.2 found.1)

theorem allSizes :
    ∃ C : ℕ, ∀ k ≥ 5,
      k+1 ≤ leastModulus k ∧ leastModulus k ≤ C*k ∧
      IsLeast (Largest k) (first k (k+1) (C*k-(k+1))) := by
  obtain ⟨K,H⟩ := sharper_linear
  let C := max 26241 (E1189.cap K)
  refine ⟨C,fun k hk => ?_⟩
  have least := exact_minimum k hk
  have bound : leastModulus k ≤ C*k := by
    by_cases h : K ≤ k
    · exact (H k h).2.1.trans (Nat.mul_le_mul_right k (le_max_left _ _))
    obtain ⟨S,hS,sz,hi⟩ := witness k hk
    have mon : E1189.cap k ≤ E1189.cap K :=
      Nat.mul_le_mul_left 12 (Nat.pow_le_pow_right (by decide) (by omega))
    have up : S.sup id ≤ C := hi.trans (mon.trans (le_max_right _ _))
    exact (least.2 ⟨S,hS,sz,rfl⟩).trans (up.trans (Nat.le_mul_of_pos_right _ (by omega)))
  refine ⟨size_lower least.1,bound,?_⟩
  rw [bounded_search hk bound]
  exact least

theorem search_and_ratio {c : ℚ} (hc : 0 < c) (cut : FactorialSieve.belowLogTwo (1 - 1/c)) :
    ∃ K : ℕ, ∀ k : ℕ, k ≥ K → c * ((k:ℚ)+4) ≤ (leastModulus k:ℚ) ∧
      leastModulus k ≤ 26241*k ∧ first k (k+1) (26241*k-(k+1)) = leastModulus k ∧
      2^k ≤ (familyAt k (26241*k)).card ^ 130 := by
  obtain ⟨K,H⟩ := sharper_linear
  obtain ⟨N,L⟩ := FactorialSieve.eventual_ratio hc cut
  refine ⟨max 5 (max N K),fun k hk => ?_⟩
  have high := (H k (by omega)).2
  exact ⟨L k (by omega),high.1,bounded_search (by omega) high.1,high.2⟩

#print axioms allSizes
#print axioms search_and_ratio
end E1189.Simple
