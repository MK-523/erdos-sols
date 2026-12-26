import PrimeAbel

/-! Bounds for the first three logarithmic moments by discrete differences. -/
noncomputable section
namespace E1189.PrimeKernel
open Finset
set_option maxHeartbeats 1000000

/-- The sequence b(i) = log(u/(i+1)) on the integer points up to u. -/
structure Differences (n : ℕ) (b : ℕ → ℝ) : Prop where
  nn : ∀ i ≤ n, 0 ≤ b i
  mono : ∀ i < n, b (i+1) ≤ b i
  last : ((n:ℝ)+1)*b n ≤ 1
  hi : ∀ i < n, ((i:ℝ)+1)*(b i - b (i+1)) ≤ 1
  lo : ∀ i < n, 1 ≤ ((i:ℝ)+2)*(b i - b (i+1))

variable {n : ℕ} {u : ℝ} {b : ℕ → ℝ}

theorem Differences.sum (h : Differences n b) :
    (n:ℝ) - b 0 ≤ total b n ∧ total b n ≤ (n:ℝ)+1 := by
  rw [uniform]
  have aux : (n:ℝ) - (b 0 - b n) ≤ ∑ i ∈ range n, ((i:ℝ)+1)*(b i - b (i+1)) := by
    rw [← sum_range_sub' b]
    have e : (n:ℝ) = ∑ _i ∈ range n, (1:ℝ) := by simp
    rw [e, ← sum_sub_distrib]
    exact sum_le_sum fun i hi => by linarith only [h.lo i (mem_range.mp hi)]
  have up : ∑ i ∈ range n, ((i:ℝ)+1)*(b i - b (i+1)) ≤ ∑ _ ∈ range n, (1:ℝ) :=
    sum_le_sum fun i hi => h.hi i (mem_range.mp hi)
  simp at up
  constructor
  · linarith only [aux, h.nn n le_rfl,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (h.nn n le_rfl)]
  · linarith only [up, h.last]

theorem Differences.second (h : Differences n b) :
    total (fun i => b i ^ 2) n ≤ 2 * ((n:ℝ)+1) := by
  have hi : ∑ i ∈ range n, ((i:ℝ)+1)*(b i^2 - b (i+1)^2) ≤
      ∑ i ∈ range n, 2*b i := by
    refine sum_le_sum fun i hi => ?_
    have e := mem_range.mp hi
    have bn := h.nn i e.le
    have d := mul_nonneg (sq_nonneg (b i - b (i+1))) (show (0:ℝ) ≤ i+1 by positivity)
    linarith only [d, mul_le_mul_of_nonneg_right (h.hi i e) bn]
  rw [← mul_sum] at hi
  have bd := mul_le_mul_of_nonneg_right h.last (h.nn n le_rfl)
  have ss := h.sum.2
  unfold total at ss
  rw [sum_range_succ] at ss
  rw [uniform]
  linarith only [hi, bd, ss, h.nn n le_rfl]

theorem Differences.third (h : Differences n b) :
    total (fun i => b i ^ 3) n ≤ 6 * ((n:ℝ)+1) := by
  have hi : ∑ i ∈ range n, ((i:ℝ)+1)*(b i^3 - b (i+1)^3) ≤
      ∑ i ∈ range n, 3*b i^2 := by
    refine sum_le_sum fun i hi => ?_
    have e := mem_range.mp hi
    have bn := h.nn i e.le
    have cn := h.nn (i+1) e
    have d := mul_nonneg (sq_nonneg (b i - b (i+1)))
      (mul_nonneg (show (0:ℝ) ≤ i+1 by positivity) (show 0 ≤ 2*b i + b (i+1) by linarith))
    linarith only [d, mul_le_mul_of_nonneg_right (h.hi i e) (sq_nonneg (b i))]
  rw [← mul_sum] at hi
  have bd := mul_le_mul_of_nonneg_right h.last (sq_nonneg (b n))
  have ss := h.second
  unfold total at ss
  rw [sum_range_succ] at ss
  rw [uniform]
  linarith only [hi, bd, ss, sq_nonneg (b n)]

theorem Differences.linear_sum (h : Differences n b) (s : Segment u n) :
    |total (fun i => ((i:ℝ)+1) * b i) n / u - u/4| ≤ 2 := by
  have hi : ∑ i ∈ range n, ((i:ℝ)+1)*(i+2)/2 * (b i - b (i+1)) ≤
      ∑ i ∈ range n, (((i:ℝ)+1)+1)/2 := by
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (h.hi i (mem_range.mp hi))
      (show (0:ℝ) ≤ i+2 by positivity)]
  have lo : ∑ i ∈ range n, ((i:ℝ)+1)/2 ≤
      ∑ i ∈ range n, ((i:ℝ)+1)*(i+2)/2 * (b i - b (i+1)) := by
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (h.lo i (mem_range.mp hi))
      (show (0:ℝ) ≤ i+1 by positivity)]
  have sn := s.low
  have su := s.high
  have up := s.pos
  have bn := h.nn n le_rfl
  have h0 := mul_nonneg (show (0:ℝ) ≤ ((n:ℝ)+1)*(n+2)/2 by positivity) bn
  have h1 := mul_le_mul_of_nonneg_right h.last (show (0:ℝ) ≤ n+2 by positivity)
  have l := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ n+1) sn
  have r := mul_self_le_mul_self up.le su
  have f : ∑ i ∈ range n, (((i:ℝ)+1)+1)/2 = ((n:ℝ)*(n+1)/2+n)/2 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_add_distrib, tri, sum_const,card_range,nsmul_eq_mul]
    ring
  have g : ∑ i ∈ range n, ((i:ℝ)+1)/2 = ((n:ℝ)*(n+1)/2)/2 := by
    simp only [div_eq_mul_inv, ← sum_mul, tri]
  rw [f] at hi
  rw [g] at lo
  rw [linear, abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ up]
    linarith only [r,h0,lo,sn,up]
  · rw [sub_le_iff_le_add,div_le_iff₀ up]
    linarith only [l,h1,hi,sn,up]

theorem Differences.weighted (h : Differences n b) (s : Segment u n) :
    |total (fun i => wt u i * b i) n - 3 * u / 4| ≤ b 0 + 4 := by
  have hh := abs_le.mp (h.linear_sum s)
  have hw : total (fun i => wt u i * b i) n =
      total b n - total (fun i => ((i:ℝ)+1) * b i) n / u := by
    unfold total
    simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold wt; ring
  rw [hw, abs_le]
  constructor <;> linarith only [h.sum.1,h.sum.2,hh.1,hh.2,s.low,s.high,h.nn 0 (Nat.zero_le _)]

end E1189.PrimeKernel
