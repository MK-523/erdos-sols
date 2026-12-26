import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit357
open Finset

private lemma run_telescope (f : ℕ → ℕ) {Q N : ℕ} (h : Q ≤ N) :
    (∑ q ∈ Ico Q N, f q) + f N = f Q + ∑ q ∈ Ico Q N, f (q+1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have eq : Ico Q (n+1) = insert n (Ico Q n) := by
      ext i
      rw [mem_insert, mem_Ico, mem_Ico]
      omega
    have fresh : n ∉ Ico Q n := by simp
    rw [eq, sum_insert fresh, sum_insert fresh]
    omega

/-- A full dyadic interval contributes more than half the width
after one unit of rounding allowance per denominator. -/
theorem run_bin (w : ℕ) {k : ℕ} (hk : 0 < k) :
    w+1 ≤ 2 * ∑ q ∈ Ico k (k*2), (w/(q+1) + 1) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k*(w+1) = ∑ _q ∈ Ico k (k*2), (w+1) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_id,
        show k*2-k = k by omega]
    _ ≤ _ := by
      rw [← Nat.mul_assoc, mul_sum]
      apply sum_le_sum
      intro q hq
      have upper : q+1 ≤ k*2 := (mem_Ico.mp hq).2
      have strict : w < (w/(q+1) + 1) * (q+1) :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp (Nat.lt_succ_self _)
      rw [Nat.mul_comm (k*2)]
      exact Nat.le_trans strict (Nat.mul_le_mul_left _ upper)

/-- Sum the contribution from all dyadic intervals. -/
theorem run_floor_sum (w R : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    R*(w+1) ≤ 2 * ∑ q ∈ Ico Q (Q*2^R), (w/(q+1) + 1) := by
  induction R with
  | zero => simp
  | succ r ih =>
    have pos : 0 < Q * 2^r := Nat.mul_pos hQ (Nat.pow_pos (by decide))
    have low : Q ≤ Q * 2^r := Nat.le_mul_of_pos_right Q (Nat.pow_pos (by decide))
    have up : Q * 2^r ≤ Q * 2^r * 2 := by omega
    have dis : Disjoint (Ico Q (Q*2^r)) (Ico (Q*2^r) (Q*2^r*2)) := by
      apply disjoint_left.mpr
      intro q h g
      exact (Nat.not_le_of_lt (mem_Ico.mp h).2) (mem_Ico.mp g).1
    rw [Nat.succ_mul, Nat.pow_succ, ← Nat.mul_assoc Q,
      ← Ico_union_Ico_eq_Ico low up, sum_union dis, Nat.mul_add 2]
    exact Nat.add_le_add ih (run_bin w pos)

/-- Retain both endpoints of the telescoping sum and the exact interval size.
This version also allows zero dyadic intervals and unrestricted starting value. -/
theorem run_sum_sharp {w a H Q R : ℕ} (C : ℕ → ℕ) (hQ : 0 < Q)
    (bound : ∀ q : ℕ, Q ≤ q → q < Q*2^R →
      (a+w)/(q+1) ≤ a/q + C q + 3*H + 2) :
    R*(w+1) + 2*(a/(Q*2^R)) ≤ 2*(∑ q ∈ Ico Q (Q*2^R), C q)
      + 2*(a/Q) + 2*((Q*2^R-Q)*(3*H+3)) := by
  have low : Q ≤ Q * 2^R := Nat.le_mul_of_pos_right Q (Nat.pow_pos (by decide))
  have tel := run_telescope (fun q => a/q) low
  have mass := run_floor_sum w R hQ
  have summed :
      (∑ q ∈ Ico Q (Q*2^R), (a/(q+1) + (w/(q+1) + 1))) ≤
      ∑ q ∈ Ico Q (Q*2^R), (a/q + C q + (3*H+3)) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨lo, hi⟩ := mem_Ico.mp hq
    have step : a/(q+1) + w/(q+1) ≤ a/q + C q + 3*H + 2 :=
      Nat.div_add_div_le_add_div.trans (bound q lo hi)
    omega
  rw [sum_add_distrib, sum_add_distrib (f := fun q => a/q + C q),
    sum_add_distrib (f := fun q => a/q), sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_id] at summed
  omega

/-- The run-count bound when the starting value is at most `Q*w`. -/
theorem run_sum {w a H Q R : ℕ} (C : ℕ → ℕ) (hQ : 1 ≤ Q) (_hR : 1 ≤ R)
    (ha : a ≤ Q*w)
    (bound : ∀ q : ℕ, Q ≤ q → q < Q*2^R →
      (a+w)/(q+1) ≤ a/q + C q + 3*H + 2) :
    R*w ≤ 2*(∑ q ∈ Ico Q (Q*2^R), C q) + 2*w + 2*(Q*2^R)*(3*H+3) := by
  have h := run_sum_sharp C hQ bound
  have start : a/Q ≤ w := Nat.div_le_of_le_mul ha
  have size := Nat.mul_le_mul_right (3*H+3) (Nat.sub_le (Q*2^R) Q)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_assoc 2 (Q*2^R)]
  omega

#print axioms run_bin
#print axioms run_floor_sum
#print axioms run_sum_sharp
#print axioms run_sum
end Credit357
