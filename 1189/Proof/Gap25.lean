import Fibres

/-! Residues left by the moduli 4, 6, 8 and 12 in a period of length 24.
The value equal to the modulus encodes an omitted class. -/
namespace E1189.TwentyFive
open Finset Zones Seven FiveWays

def GP (i j k l : ℕ) :=
  (range 24).filter fun x => x%4 ≠ i ∧ x%6 ≠ j ∧ x%8 ≠ k ∧ x%12 ≠ l

def pairBoth (S : Finset ℕ) : Prop :=
  ∀ b ∈ range 2, ∃ x ∈ range 12, x%2 = b ∧ x ∈ S ∧ x+12 ∈ S

instance (S : Finset ℕ) : Decidable (pairBoth S) := by
  unfold pairBoth
  infer_instance

set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

theorem gp_cert : ∀ i ∈ range 5, ∀ j ∈ range 7, ∀ k ∈ range 9, ∀ l ∈ range 13,
    (GP i j k l).card ≤ 10 →
      (9 ≤ (GP i j k l).card ∧ i < 4 ∧ j < 6 ∧ k < 8 ∧ l < 12 ∧
        (∀ b ∈ range 2, 2 ≤ ((GP i j k l).filter fun x => x%2 = b).card) ∧
        ((GP i j k l).card = 9 →
          ¬pairBoth (GP i j k l) ∧
          ∀ b ∈ range 2, 3 ≤ ((GP i j k l).filter fun x => x%2 = b).card)) := by
  decide +kernel

#print axioms gp_cert

end E1189.TwentyFive
