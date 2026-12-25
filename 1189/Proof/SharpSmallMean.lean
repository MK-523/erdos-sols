import SharpSmallMeanBase
import SharpLowerDensity

/-! # Mean logarithmic size and Markov bounds for the small-prime part

The bound is uniform in y. Its constant suffices in the sharp construction
because the exponent defining y can be chosen arbitrarily small.
-/
namespace E1189.SmallMean
open Finset SharpPool
set_option maxHeartbeats 2400000
variable {x y n s b i j : ℕ}

theorem log_part (y n : ℕ) :
    Real.log (part y n) = ∑ p ∈ primes y,(n.factorization p:ℝ) * Real.log p := by
  unfold part
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow,Real.log_pow]
  · intro p hp
    exact_mod_cast (Nat.pow_pos (mem_primes.mp hp).1.pos : 0 < p ^ n.factorization p).ne'

theorem mean (x : ℕ) (hy : 1 ≤ y) :
    (∑ n ∈ Icc 1 x, Real.log (part y n)) ≤ 3 * (x:ℝ) * Real.log y := by
  have cast : (∏ n ∈ Icc 1 x,(part y n:ℝ)) ≤ (y:ℝ)^(3*x) := by
    exact_mod_cast product_le x hy
  have pos (n : ℕ) : 0 < (part y n:ℝ) := Nat.cast_pos.mpr (part_pos _ _)
  have le := Real.log_le_log (Finset.prod_pos (fun n _ => pos n)) cast
  rw [Real.log_prod (fun n _ => (pos n).ne'),Real.log_pow] at le
  push_cast at le
  exact le

theorem weighted_mean (x : ℕ) (hy : 1 ≤ y) :
    (∑ n ∈ Icc 1 x, ∑ p ∈ primes y,(n.factorization p:ℝ) * Real.log p) ≤
      3 * (x:ℝ) * Real.log y := by
  simp_rw [←log_part]
  exact mean x hy

theorem markov {A : Finset ℕ} (hy : 1 ≤ y) {t : ℝ}
    (sub : A ⊆ Icc 1 x) (high : ∀ n ∈ A,t ≤ Real.log (part y n)) :
    (A.card:ℝ) * t ≤ 3 * (x:ℝ) * Real.log y := by
  apply le_trans _ (mean x hy)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun n _ _ => Real.log_nonneg (by exact_mod_cast (part_pos y n : 1 ≤ part y n))))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum high

def large (x y s : ℕ) := (Icc 1 x).filter (fun n => s ≤ part y n)

theorem markov_log (x : ℕ) (hy : 1 ≤ y) (hs : 1 ≤ s) :
    ((large x y s).card:ℝ) * Real.log s ≤ 3 * (x:ℝ) * Real.log y := by
  apply markov hy (filter_subset _ _)
  intro n hn
  apply Real.log_le_log (Nat.cast_pos.mpr hs)
  exact Nat.cast_le.mpr (mem_filter.mp hn).2

theorem markov_pow (x s : ℕ) (hy : 1 ≤ y) :
    s^(large x y s).card ≤ y^(3*x) := by
  apply le_trans _ (product_le x hy)
  apply le_trans _ (prod_le_prod_of_subset_of_one_le' (show large x y s ⊆ Icc 1 x from
    filter_subset _ _) (fun n _ _ => part_pos y n))
  rw [←prod_const]
  exact prod_le_prod' (fun _ hn => (mem_filter.mp hn).2)

theorem markov_integral (x i j : ℕ) (hb : 2 ≤ b) :
    j * (large x (b^i) (b^j)).card ≤ 3 * x * i := by
  have h := markov_pow x (b^j) (Nat.pow_pos (show 0 < b by omega) : 1 ≤ b^i)
  rw [←pow_mul,←pow_mul,Nat.mul_comm i] at h
  exact (Nat.pow_le_pow_iff_right hb).mp h

theorem markov_ratio {A : Finset ℕ} {a c : ℝ} (hy : 1 ≤ y)
    (hx : 1 < x)
    (sub : A ⊆ Icc 1 x) (small : Real.log y ≤ a * Real.log x)
    (high : ∀ n ∈ A,c * Real.log x ≤ Real.log (part y n)) :
    (A.card:ℝ) * c ≤ 3 * (x:ℝ) * a := by
  apply le_of_mul_le_mul_right _ (Real.log_pos (show 1 < (x:ℝ) by exact_mod_cast hx))
  rw [mul_assoc,mul_assoc]
  exact (markov hy sub high).trans (mul_le_mul_of_nonneg_left small (by positivity))

#print axioms weighted_mean
#print axioms markov_log
#print axioms markov_integral
#print axioms markov_ratio
end E1189.SmallMean
