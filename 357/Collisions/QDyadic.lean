import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit357
open Finset

/-- The pointwise lower bound contributes at least A after multiplying
the sum on each dyadic interval by 2B. -/
theorem q_dyadic (f : ℕ → ℕ) (A B R : ℕ) (bp : 0 < B)
    (lower : ∀ t < 2^R, A ≤ (B*t+1)*f t) :
    R*A ≤ 2*B*(∑ t ∈ range (2^R), f t) := by
  induction R with
  | zero => simp
  | succ r ih =>
    have split : 2^(r+1) = 2^r + 2^r := by rw [Nat.pow_succ,Nat.mul_two]
    rw [split] at lower
    have first := ih (fun t ht => lower t (ht.trans_le (Nat.le_add_right _ _)))
    rw [split, sum_range_add, Nat.succ_mul, Nat.mul_add (2*B)]
    refine Nat.add_le_add first ?_
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (show 0 < 2 by decide))
    calc
      2^r*A = ∑ _i ∈ range (2^r), A := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ i ∈ range (2^r), (2^r*(2*B))*f (2^r+i) := by
        apply sum_le_sum
        intro i hi
        have lt : 2^r+i < 2^r+2^r := Nat.add_lt_add_left (mem_range.mp hi) _
        have cap : B*(2^r+i)+1 ≤ 2^r*(2*B) := by
          have bound := Nat.mul_lt_mul_of_pos_left lt bp
          rw [← Nat.two_mul] at bound
          exact (Nat.succ_le_of_lt bound).trans (le_of_eq (by ac_rfl))
        exact (lower _ lt).trans (Nat.mul_le_mul_right _ cap)
      _ = _ := by rw [← mul_sum,Nat.mul_assoc]

#print axioms q_dyadic
end Credit357
