import Slope
import Mathlib.Data.Real.Basic

/-! Finite estimates for the right endpoint sums on [1,2]. -/
namespace E1189.FactorialSieve
open Finset

theorem harmonicBlock_real (n : ℕ) :
    (harmonicBlock n : ℝ) = ∑ j ∈ range n, (1:ℝ) / ((n:ℝ) + (j:ℝ) + 1) := by
  have eq : Icc 1 n = Ico 1 (n+1) := by ext; simp only [mem_Icc,mem_Ico]; omega
  rw [harmonicBlock,eq,sum_Ico_eq_sum_range,Nat.add_sub_cancel,Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

/-- The difference between the left endpoint sum and the right one. -/
theorem left_blocks (n : ℕ) :
    (∑ j ∈ range n, (1:ℝ) / ((n:ℝ) + (j:ℝ))) =
      (harmonicBlock n : ℝ) + 1 / (2 * (n:ℝ)) := by
  have telescopes := sum_range_sub' (fun j : ℕ => (1:ℝ) / ((n:ℝ) + (j:ℝ))) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,←add_assoc,sum_sub_distrib] at telescopes
  rw [←harmonicBlock_real] at telescopes
  have e : (1:ℝ) / (n:ℝ) - 1 / ((n:ℝ)+(n:ℝ)) = 1 / (2 * (n:ℝ)) := by
    rw [←two_mul,sub_eq_iff_eq_add,←two_mul,←mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  linarith only [telescopes,e]

theorem sandwich (f : ℝ → ℝ)
    (hl : ∀ t : ℝ, 0 < t → 1 / (t + 1) < f (t + 1) - f t)
    (hu : ∀ t : ℝ, 0 < t → f (t + 1) - f t ≤ 1 / t)
    (hm : ∀ t : ℝ, 0 < t → f (t+t) - f t = f 2) {n : ℕ} (hn : 1 ≤ n) :
    (harmonicBlock n : ℝ) < f 2 ∧ f 2 ≤ (harmonicBlock n : ℝ) + 1/(2*(n:ℝ)) := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have tel := sum_range_sub (fun j : ℕ => f ((n:ℝ) + (j:ℝ))) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,←add_assoc,hm _ np] at tel
  constructor
  · rw [harmonicBlock_real,←tel]
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      (fun j _ => hl _ (by positivity))
  · rw [←left_blocks n,←tel]
    exact sum_le_sum (fun j _ => hu _ (by positivity))

end E1189.FactorialSieve
