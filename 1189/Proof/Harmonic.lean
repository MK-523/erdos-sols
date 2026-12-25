import Distribution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# Summation by parts with a prefix error

Divide the increment at step j by r+j. A nonnegative surplus carried
from that step to the next can only lose weight. The initial surplus B
therefore costs at most B/(r+1) over the whole sum.
-/
namespace E1189.Harmonic
open Finset

/-- Prefix inequality retaining the remaining surplus. -/
theorem partial_bound {r : ℕ} (A : ℚ) (g s : ℕ → ℚ)
    (step : ∀ i : ℕ, A + s (i+1) = s i + ((r:ℚ) + ↑(i+1)) * g (i+1))
    {n : ℕ} (pos : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ s i) :
    (∑ j ∈ Icc 1 n, A / ((r:ℚ) + j)) + s n / ((r:ℚ) + ↑(n+1)) ≤
      s 0 / ((r:ℚ) + 1) + ∑ j ∈ Icc 1 n, g j := by
  induction n with
  | zero => simp
  | succ i ih =>
    have prev := ih (fun j hj hji => pos j hj (by omega))
    let D := (r:ℚ) + ↑(i+1)
    have hd : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (Nat.succ_pos i))
    have le : D ≤ (r:ℚ) + ↑(i+1+1) :=
      add_le_add_right (Nat.cast_le.mpr (Nat.le_succ _)) _
    have cost := div_le_div_of_nonneg_left (pos (i+1) (by omega) (by omega)) hd le
    have eq : A / D + s (i+1) / D = s i / D + g (i+1) := by
      rw [← add_div, step, add_div]
      exact congrArg (s i / D + ·) (mul_div_cancel_left₀ _ hd.ne')
    rw [sum_Icc_succ_top (by omega : 1 ≤ i+1),
      sum_Icc_succ_top (by omega : 1 ≤ i+1)]
    refine le_trans (add_le_add_right cost _) ?_
    rw [add_assoc,eq,← add_assoc,← add_assoc]
    exact add_le_add_left prev _

/-- Removing the linear factor from the prefix estimates recovers a
harmonic sum. The error B is paid only once. -/
theorem recover {r A B N : ℕ} (hr : 1 ≤ r) (c : ℕ → ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ r →
      A*i ≤ B + N * ∑ j ∈ Icc 1 i, (r+j)*c j) :
    (∑ j ∈ Icc 1 r, (A:ℚ) / (r+j)) ≤
      (B:ℚ)/(r+1) + N * (↑(∑ j ∈ Icc 1 r, c j):ℚ) := by
  let s := fun i : ℕ => ((B + N * ∑ j ∈ Icc 1 i, (r+j)*c j : ℕ) : ℚ) - ↑(A*i)
  let g := fun j : ℕ => (N:ℚ) * c j
  have pos (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) : 0 ≤ s i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (h i hi hir))
  have step (i : ℕ) : (A:ℚ) + s (i+1) = s i + ((r:ℚ) + ↑(i+1)) * g (i+1) := by
    unfold s g
    rw [sum_Icc_succ_top (by omega : 1 ≤ i+1)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  have at0 : s 0 = (B:ℚ) := by
    simp [s]
  have sumg : (∑ j ∈ Icc 1 r, g j) = (N:ℚ) * (↑(∑ j ∈ Icc 1 r, c j):ℚ) := by
    unfold g
    rw [Nat.cast_sum,mul_sum]
  have p := partial_bound (r:=r) (A:ℚ) g s step pos
  rw [at0,sumg] at p
  exact (le_add_of_nonneg_right (div_nonneg (pos r hr le_rfl)
     (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans p

#print axioms recover

end E1189.Harmonic
