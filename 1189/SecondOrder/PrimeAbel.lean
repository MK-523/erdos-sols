import PrimeDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Finite summation by parts on the integer points 1,...,n+1. -/
noncomputable section
namespace E1189.PrimeKernel
open Finset
set_option maxHeartbeats 1000000

abbrev total (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i

theorem tot_next (f : ℕ → ℝ) (n : ℕ) :
    total f (n+1) = total f n + f (n+1) := by
  unfold total
  rw [sum_range_succ]

theorem abel (a w : ℕ → ℝ) (n : ℕ) :
    total (fun i => a i * w i) n =
      total a n * w n + ∑ i ∈ range n, total a i * (w i - w (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [tot_next, ih, tot_next, sum_range_succ]
    ring

theorem abel_bound {a w : ℕ → ℝ} {n : ℕ} {D : ℝ}
    (ha : ∀ i ≤ n, |total a i| ≤ D)
    (hw : 0 ≤ w n) (hm : ∀ i < n, w (i+1) ≤ w i) :
    |total (fun i => a i * w i) n| ≤ D * w 0 := by
  rw [abel]
  refine (abs_add_le _ _).trans ?_
  have h : |∑ i ∈ range n, total a i * (w i - w (i+1))| ≤
      D * (w 0 - w n) := by
    rw [← sum_range_sub' w, mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm i h))]
    exact mul_le_mul_of_nonneg_right (ha i h.le) (sub_nonneg.mpr (hm i h))
  rw [abs_mul, abs_of_nonneg hw]
  linarith only [h, mul_le_mul_of_nonneg_right (ha n le_rfl) hw]

theorem uniform (w : ℕ → ℝ) (n : ℕ) :
    total w n = (n+1 : ℝ) * w n +
      ∑ i ∈ range n, ((i:ℝ)+1) * (w i - w (i+1)) := by
  simpa [total] using abel (fun _ => 1) w n

theorem tri (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem linear (w : ℕ → ℝ) (n : ℕ) :
    total (fun i => ((i:ℝ)+1) * w i) n =
      ((n:ℝ)+1)*(n+2)/2 * w n +
        ∑ i ∈ range n, ((i:ℝ)+1)*(i+2)/2 * (w i - w (i+1)) := by
  simpa [total, tri, add_assoc, one_add_one_eq_two] using abel (fun i => (i:ℝ)+1) w n

structure Segment (u : ℝ) (n : ℕ) : Prop where
  low : (n:ℝ)+1 ≤ u
  high : u ≤ (n:ℝ)+2

variable {u : ℝ} {n : ℕ}

theorem Segment.pos (s : Segment u n) : 0 < u := by
  linarith only [s.low, Nat.cast_nonneg (α:=ℝ) n]

theorem Segment.one (s : Segment u n) : 1 ≤ u := by
  linarith only [s.low, Nat.cast_nonneg (α:=ℝ) n]

theorem Segment.wt_nn (s : Segment u n) (i : ℕ) (h : i ≤ n) : 0 ≤ wt u i := by
  unfold wt
  rw [sub_nonneg, div_le_iff₀ s.pos]
  linarith only [s.low, show (i:ℝ) ≤ n by exact_mod_cast h]

theorem Segment.wt_le (s : Segment u n) (i : ℕ) : wt u i ≤ 1 := by
  unfold wt
  exact sub_le_self _ (div_nonneg (by positivity) s.pos.le)

theorem Segment.wt_mono (s : Segment u n) (i : ℕ) : wt u (i+1) ≤ wt u i := by
  unfold wt
  rw [Nat.cast_succ]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) s.pos.le) _

theorem Segment.first (s : Segment u n) :
    |total (wt u) n - u/2| ≤ 1 := by
  unfold total wt
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, tri, Nat.cast_succ]
  simp only [← div_eq_mul_inv]
  rw [abs_le]
  have l := s.low
  have h := s.high
  have hu := s.pos
  have e : (u-(n+1))^2 ≤ 1 := by
    nlinarith only [show 0 ≤ (u-(n+1))*(n+2-u) from
      mul_nonneg (by linarith only [l]) (by linarith only [h]), h]
  constructor <;> field_simp <;> nlinarith only [e, sq_nonneg (u-(n+1)),l,hu,s.one]

end E1189.PrimeKernel
