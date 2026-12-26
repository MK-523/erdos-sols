import PackedCensus
import Example63
import Catalog1189

/-! Final statements for the deterministic sum using one fixed set of
candidate moduli, compared directly with the original count. -/
noncomputable section
namespace E1189.Grouped
open Finset Filter Topology Real
set_option maxHeartbeats 900000

/-- Upper bound on the number of representative scores, uniform in the pool. -/
theorem evaluations_upper_power (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ V : Finset ℕ,
      (evaluations V n : ℝ) ≤ (Results.I n : ℝ) * Real.exp (ε * Real.log (Results.I n : ℝ)) := by
  have h := (Scale.log_vs_value 2).eventually (gt_mem_nhds
    (show (0:ℝ) < ε/212 by positivity))
  filter_upwards [eventually_ge_atTop 10, Sampling.count_lower, Scale.eventual_pos, h]
    with n hn hlo hp he
  rw [div_lt_iff₀ hp] at he
  have hi : 0 < (Results.I n:ℝ) := by
    rw [Results.original]
    exact Nat.cast_pos.mpr (Short.total_pos (by omega))
  intro V
  apply (eval_upper V hn).trans
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hi.le
  linarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hlo hε.le]

theorem packed_error : ∀ᶠ n : ℕ in atTop, run (typical n) n ≤ Catalog.count n ∧
    (Catalog.count n - run (typical n) n) * 2^n ≤ Catalog.count n := by
  simp_rw [Catalog.count_eq,packed_typical]
  exact relative_error

theorem packed_limit :
    Tendsto (fun n => (Catalog.count n : ℝ) / run (typical n) n) atTop (𝓝 1) := by
  simp_rw [Catalog.count_eq,packed_typical]
  exact equivalent

theorem packed_exact (n : ℕ) : run (domain (Hyper.periods n)) n = Catalog.count n :=
  (packed_all n).trans (Catalog.count_eq n).symm

#print axioms Barrier.Change.irred
#print axioms Barrier.no_pivot
#print axioms ArithmeticGap.score_eq
#print axioms invariant
#print axioms BlockCount.records_saving
#print axioms Example63.family_size
#print axioms Example63.family_irred
#print axioms Example63.one_record
#print axioms Example63.batch_size
#print axioms typical_precision
#print axioms membership
#print axioms finite_error
#print axioms relative_error
#print axioms packed_error
#print axioms evaluations_upper_power
#print axioms packed_exact
#print axioms packed_limit

end E1189.Grouped

