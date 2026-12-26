import PrimeFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From the Chebyshev error to the triangular sum over primes

Only the estimate |θ(x)−x| = O(x/log² x) on integer arguments is needed.
The transfer works directly on finite differences. In particular it does
not assume an expansion for either π(x) or the sum of primes.
-/
noncomputable section
namespace E1189.PrimeKernel
open Finset Filter Real
set_option maxHeartbeats 1200000

def gap (u : ℝ) (i : ℕ) := log u - log ((i:ℝ)+1)

def primeLog (m : ℕ) : ℝ := ∑ p ∈ (range (m+1)).filter Nat.Prime, log p

def dev (i : ℕ) := flag i * log ((i:ℝ)+1) - 1

theorem total_dev (n : ℕ) :
    total dev n = primeLog (n+1) - ((n:ℝ)+1) := by
  unfold total dev primeLog
  rw [sum_filter]
  conv_rhs => rw [sum_range_succ']
  rw [sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_succ]
  simp only [Nat.not_prime_zero, if_false, add_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold flag
  rw [Nat.cast_succ]
  split <;> simp

theorem log_cost {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    v * (log w-log v) ≤ w-v := by
  have h := log_le_sub_one_of_pos (div_pos hw hv)
  rw [log_div hw.ne' hv.ne',le_sub_iff_add_le, le_div_iff₀ hv] at h
  linarith only [h]

theorem log_gap {u : ℝ} {n : ℕ} (s : Segment u n) :
    Differences n (gap u) := by
  constructor
  · intro i hi
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by linarith only [s.low,show (i:ℝ) ≤ n by exact_mod_cast hi]))
  · intro i hi
    unfold gap
    rw [Nat.cast_succ]
    exact sub_le_sub_left (Real.log_le_log (by positivity) (by linarith)) _
  · unfold gap
    linarith only [s.high,log_cost (by positivity : (0:ℝ) < n+1) s.pos]
  · intro i hi
    unfold gap
    rw [Nat.cast_succ]
    linarith only [log_cost (by positivity : (0:ℝ) < i+1) (by positivity : (0:ℝ) < (i+1:ℝ)+1)]
  · intro i hi
    unfold gap
    rw [Nat.cast_succ]
    linarith only [log_cost (by positivity : (0:ℝ) < (i+1:ℝ)+1) (by positivity : (0:ℝ) < i+1)]

theorem log_pow_growth (x : ℝ) (hx : 1 ≤ x) (d : ℕ) (hd : 0 < d) :
    (log x)^d ≤ (d:ℝ)^d*x := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h := Real.add_one_le_exp (log x / d)
  have hh := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hx) hp.le)
    (show log x/d ≤ exp (log x/d) by linarith only [h]) d
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne', Real.exp_log (by linarith only [hx]),
    div_pow, div_le_iff₀ (by positivity)] at hh
  simpa only [mul_comm] using hh

theorem scale_log {u m : ℝ} (hm : 1 ≤ m) (hu : m ≤ u) :
    m * log u ^ 2 ≤ (1 + log m ^ 2) * (8*u) := by
  have mp : 0 < m := by linarith only [hm]
  have up := mp.trans_le hu
  have h := log_pow_growth (u/m) ((one_le_div mp).mpr hu) 2 (by decide)
  rw [log_div up.ne' mp.ne'] at h
  norm_num at h
  have a := mul_le_mul_of_nonneg_left h mp.le
  rw [← mul_assoc, mul_comm m 4, mul_assoc, mul_div_cancel₀ _ mp.ne'] at a
  linarith only [a, mul_nonneg mp.le (sq_nonneg (log u - 2*log m)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (log m)), mul_nonneg mp.le (sq_nonneg (log m))]

/-- Standard quantitative PNT, required only at the positive integers. -/
def ThetaError : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |primeLog n - (n:ℝ)| * log n ^ 2 ≤ C * n

private theorem all_bound (h : ThetaError) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |primeLog n - (n:ℝ)| * (1 + log n ^ 2) ≤ C * n := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  let b (n : ℕ) := |primeLog n - (n:ℝ)| * (1 + log n ^ 2)
  have bn (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  let B := ∑ i ∈ range (N+4), b i
  have hp : 0 ≤ B := sum_nonneg fun i _ => bn i
  refine ⟨B+5*C, by positivity, ?_⟩
  intro n hn
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hz : n < N+4
  · have a : b n ≤ B := single_le_sum (s:=range (N+4)) (f:=b)
      (fun i _ => bn i) (mem_range.mpr hz)
    exact a.trans ((le_mul_of_one_le_right hp nn).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)))
  have hl : (1:ℝ)/2 ≤ log n := by
    have a := log_cost (by linarith : (0:ℝ) < n) zero_lt_one
    rw [log_one] at a
    have nt : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
    linarith only [a,nt]
  have e : 1 + log n ^ 2 ≤ 5*log n ^ 2 := by nlinarith only [hl]
  linarith only [hN n (by omega),
    mul_le_mul_of_nonneg_left e (abs_nonneg (primeLog n - (n:ℝ))),
    mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) n)]

def TriangularError : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ Real.log u → 0 < u →
    |(2*Real.log u)^3 * P u - (2*Real.log u)^2 - 3*(2*Real.log u)| ≤ K

theorem transfer (h : ThetaError) : TriangularError := by
  obtain ⟨C,hC,hb⟩ := all_bound h
  refine ⟨8*(3*(8*C)+224), by positivity, ?_⟩
  intro u hl hu
  have hone : 1 ≤ u := (log_nonneg_iff hu).mp (by linarith only [hl])
  obtain ⟨n,hf,s⟩ := segment_exists hone
  have hd : 0 < log u := by linarith only [hl]
  have hbnd : ∀ i ≤ n, |total dev i| ≤ 8*C*u / log u ^ 2 := by
    intro i hi
    rw [total_dev, le_div_iff₀ (by positivity)]
    have hm : (1:ℝ) ≤ (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hmu : (i:ℝ)+1 ≤ u := by linarith only [s.low,show (i:ℝ) ≤ n by exact_mod_cast hi]
    have hn := hb (i+1) (by omega)
    rw [Nat.cast_succ] at hn
    apply le_of_mul_le_mul_left _ (show 0 < 1 + log ((i:ℝ)+1)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (log u)),
      mul_le_mul_of_nonneg_left (scale_log hm hmu) hC]
  have hL := log_pow_growth u hone 3 (by decide)
  norm_num at hL
  exact finite_transfer s hf (log_gap s) hl (by simp [gap]) hbnd
    (fun i => by simp [dev,gap]) hL (by rw [div_mul_cancel₀ _ (by positivity)])
/-- Equivalent unnormalized form, using 1 − (p−1)/u for the kernel. -/
theorem triangular_form (h : TriangularError) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ log u → 0 < u →
      |(∑ p ∈ (range (⌊u+1⌋₊+1)).filter Nat.Prime,
            max (1 - (↑(p-1) : ℝ)/u) 0) -
        u/(2 * log u)*(1 + 3/(2 * log u))| ≤ K * u / (log u)^3 := by
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K/8, by positivity, ?_⟩
  intro u hl hu
  have hp : 0 < log u := by linarith only [hl]
  have hw : (∑ p ∈ (range (⌊u+1⌋₊+1)).filter Nat.Prime,
            max (1 - (↑(p-1) : ℝ)/u) 0) = u*P u := by
    unfold P
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (↑(i-1):ℝ) ≤ u
    · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_left
        (sub_nonneg.mpr (show (↑(i-1):ℝ)*u⁻¹ ≤ 1 by
          rw [← div_eq_mul_inv, div_le_iff₀ hu]
          simpa using hi))]
      field_simp
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hi)), max_eq_right
        (sub_nonpos.mpr (show 1 ≤ (↑(i-1):ℝ)*u⁻¹ by
          rw [← div_eq_mul_inv, le_div_iff₀ hu]
          simpa using le_of_not_ge hi))]
      ring
  have e : u*P u-u/(2 * log u)*(1 + 3/(2 * log u)) =
      ((2*log u)^3 * P u - (2*log u)^2 - 3*(2*log u)) * (u / (2*log u)^3) := by
    field_simp
    ring
  rw [hw, e, abs_mul, abs_of_pos (show 0 < u / (2*log u)^3 by positivity)]
  apply (mul_le_mul_of_nonneg_right (hb u hl hu) (by positivity :
    0 ≤ u / (2*log u)^3)).trans
  exact le_of_eq (by field_simp; ring)

#print axioms transfer
end E1189.PrimeKernel
