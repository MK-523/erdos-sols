import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit357
open Finset

private lemma wide_one {a w H q k c : ℕ} (hq : 1 ≤ q) (ha : 2*a ≤ q*w)
    (bound : (a+w)/(q+1) ≤ a/q + c + 12*(k+1)*(H+1)) :
    w ≤ 2*(q+1)*c + (q+1)*(H+1)*(24*k+26) := by
  have trunc := Nat.div_mul_le_self a q
  have half : 2*(a/q) ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Nat.mul_left_comm, Nat.mul_comm q (a/q)]
    omega
  have top : a+w < (a/q + c + 12*(k+1)*(H+1) + 1) * (q+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp (Nat.lt_succ_of_le bound)
  have err : 12*(k+1)*(H+1)*(q+1) = 12*((q+1)*(H+1))*(k+1) := by ac_rfl
  have one : q+1 ≤ (q+1)*(H+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_succ (a/q),
    Nat.mul_comm c, err, Nat.mul_succ (12*((q+1)*(H+1))),
    Nat.mul_assoc 12] at top
  rw [Nat.mul_assoc 2, Nat.mul_add, Nat.mul_left_comm _ 24, Nat.mul_comm _ 26]
  omega

private lemma wide_triangular (h : ℕ) :
    (∑ k ∈ range h, (24*k+26)) = h*(12*h+14) := by
  induction h with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- Summing the linear error exactly gives a quadratic cost in the number of trials. -/
theorem wide_sum_sharp {a w H q h T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q)
    (ha : 2*a ≤ q*w)
    (bound : ∀ k < h, (a+w)/(q+1) ≤ a/q + C k + 12*(k+1)*(H+1))
    (budget : (∑ k ∈ range h, C k) ≤ T) :
    h*w ≤ 2*(q+1)*T + (q+1)*(H+1)*h*(12*h+14) := by
  have total : (∑ _k ∈ range h, w) ≤
      ∑ k ∈ range h, (2*(q+1)*C k + (q+1)*(H+1)*(24*k+26)) := by
    apply sum_le_sum
    intro k hk
    exact wide_one hq ha (bound k (mem_range.mp hk))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, sum_add_distrib,
    ← mul_sum, ← mul_sum, wide_triangular, ← Nat.mul_assoc ((q+1)*(H+1))] at total
  exact total.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ budget) _)

theorem wide_sum {a w H q h T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (ha : 2*a ≤ q*w)
    (bound : ∀ k < h, (a+w)/(q+1) ≤ a/q + C k + 12*(k+1)*(H+1))
    (budget : (∑ k ∈ range h, C k) ≤ T) :
    h*w ≤ 4*(q+1)*T + 64*(q+1)*h*h*(H+1) := by
  apply (wide_sum_sharp C hq ha bound budget).trans
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide))
  · calc
      _ ≤ (q+1)*(H+1)*h*(64*h) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl

/-- Choose the number of trials near the maximum of the quadratic lower bound. -/
theorem wide_optimize {w H q h T : ℕ} (large : 224*(q+1)*(H+1) ≤ w)
    (pick : h = w/(24*((q+1)*(H+1))))
    (cost : h*w ≤ 2*(q+1)*T + (q+1)*(H+1)*h*(12*h+14)) :
    w*w ≤ 128*(q+1)^2*(H+1)*T := by
  let A := (q+1)*(H+1)
  rw [Nat.mul_assoc 224] at large
  change 224*A ≤ w at large
  change h = w/(24*A) at pick
  change h*w ≤ 2*(q+1)*T + A*h*(12*h+14) at cost
  have pos : 0 < 24*A :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos H))
  have low : 24*(A*h) ≤ w := by
    rw [← Nat.mul_assoc, pick]
    exact Nat.mul_div_le _ _
  have high : w ≤ 28*(A*h) := by
    have up : w < (h+1)*(24*A) := by
      rw [pick]
      exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm (h+1), Nat.mul_succ, Nat.mul_assoc] at up
    omega
  have error : 16*(A*h*(12*h+14)) ≤ 9*(h*w) := by
    calc
      _ = h*(16*(A*(12*h+14))) := by ac_rfl
      _ ≤ h*(9*w) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add A, Nat.mul_left_comm A 12, Nat.mul_comm A 14]
        omega
      _ = _ := by ac_rfl
  have gain : 7*(h*w) ≤ 32*((q+1)*T) := by
    rw [Nat.mul_assoc 2] at cost
    omega
  calc
    w*w ≤ 28*(A*h)*w := Nat.mul_le_mul_right _ high
    _ = 4*A*(7*(h*w)) := by
      rw [show (28 : ℕ) = 4*7 from rfl]
      ac_rfl
    _ ≤ 4*A*(32*((q+1)*T)) := Nat.mul_le_mul_left _ gain
    _ = 128*(q+1)^2*(H+1)*T := by
      dsimp [A]
      rw [Nat.pow_two, show (128 : ℕ) = 4*32 from rfl]
      ac_rfl

/-- Only the first `w / (24 * ((q+1) * (H+1)))` trials are needed. -/
theorem wide_quadratic {a w H q T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q)
    (ha : 2*a ≤ q*w) (large : 224*(q+1)*(H+1) ≤ w)
    (bound : ∀ k < w/(24*((q+1)*(H+1))),
      (a+w)/(q+1) ≤ a/q + C k + 12*(k+1)*(H+1))
    (budget : (∑ k ∈ range (w/(24*((q+1)*(H+1)))), C k) ≤ T) :
    w*w ≤ 128*(q+1)^2*(H+1)*T :=
  wide_optimize large rfl (wide_sum_sharp C hq ha bound budget)

theorem wide_quadratic_2048 {a w H q T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q)
    (ha : 2*a ≤ q*w) (large : 256*(q+1)*(H+1) ≤ w)
    (bound : ∀ k < w/(24*((q+1)*(H+1))),
      (a+w)/(q+1) ≤ a/q + C k + 12*(k+1)*(H+1))
    (budget : (∑ k ∈ range (w/(24*((q+1)*(H+1)))), C k) ≤ T) :
    w*w ≤ 2048*(q+1)^2*(H+1)*T := by
  have size : 224*(q+1)*(H+1) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 224 ≤ 256 by decide))).trans large
  apply (wide_quadratic C hq ha size bound budget).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (show 128 ≤ 2048 by decide)))

#print axioms wide_sum_sharp
#print axioms wide_sum
#print axioms wide_optimize
#print axioms wide_quadratic
#print axioms wide_quadratic_2048
end Credit357
