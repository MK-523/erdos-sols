import PureTally
import PureZero
import PureSafe
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

theorem overlap_eq (x y : ℕ) : overlap x y = (x &&& y) := by
  have E (i q r s t u v a b : ℕ) :
      (residual x y i q r s t u v a b = 0) ↔ Tally.EqBits x y i q r s t u v a b := by
    simp only [residual,Nat.add_eq_zero_iff,gap_zero,Tally.EqBits,and_assoc]
  rw [overlap_count,← Tally.count_bits (n:=x+y+1) (by omega : x<x+y+1)
    (by omega : y<x+y+1)]
  simp only [E]

theorem ar_band (hx : Arith X) (hy : Arith Y) : Arith (fun k => X k &&& Y k) := by
  simp_rw [← overlap_eq]
  exact ar_overlap hx hy

theorem eliminate (hf : Basic X) : Arith X := by
  induction hf with
  | var => exact .var
  | lit c => exact .lit c
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | sub _ _ a b => exact .sub a b
  | div _ _ a b => exact .div a b
  | pow _ _ a b => exact .pow a b
  | band _ _ a b => exact ar_band a b

theorem arithmetic : Arith explicitM := eliminate basic_membership
theorem three_operations : Safe explicitM := Safe.of_arith arithmetic

#print axioms overlap_eq
#print axioms arithmetic
#print axioms three_operations
end E1189.Pure
