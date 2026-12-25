import ShortAvoid
/-! A bounded ordering of the prime-power axes together with short exceptions. -/
noncomputable section
namespace E1189.Short
open Finset Expanded
open scoped Classical

def Packed (n L : ℕ) (S : Finset ℕ) : Prop :=
  ∃ xs : List Ax, xs.length ≤ n ∧
    (∀ t ∈ xs, t.1.Prime ∧ t.1 ≤ n+1 ∧ t.2 ≤ n+1) ∧
    ∃ s : Fin n → ℕ, univ.image s = S ∧
      ∀ j : Fin n, 0 < s j ∧
        (∀ t : Ax, t.1.Prime → radius t ∣ s j → t ∈ xs) ∧
        ∃ r : ℕ, (∑ t ∈ (xs.take r).toFinset, (t.1-2)) ≤ j.val+1 ∧
          (footprint (xs.toFinset \ (xs.take r).toFinset) (s j)).card ≤ L

end E1189.Short
