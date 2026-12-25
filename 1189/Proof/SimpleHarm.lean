import Certificate

/-! # Harmonic numbers under products and powers

Once the first n summands have been kept, each further block of n
summands indexed from j*n to (j+1)*n-1 contributes at most 1/j.
-/
namespace E1189.Simple
open Construct.Data Finset

theorem harmonic_mono {k n : ℕ} (h : k ≤ n) : harmonic k ≤ harmonic n := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ =>
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)

theorem harmonic_nonneg (k : ℕ) : 0 ≤ harmonic k := by
  simpa [harmonic] using harmonic_mono (Nat.zero_le k)

theorem harmonic_blocks (n m : ℕ) : harmonic (n*(m+1)) ≤ harmonic n + harmonic m := by
  by_cases hn : n = 0
  · simpa [hn, harmonic] using harmonic_nonneg m
  have pn : 0 < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  induction m with
  | zero => simp [harmonic]
  | succ i ih =>
    have pj : 0 < (↑(i+1) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have block :
        (∑ x ∈ range n, 1 / ((↑(n*(i+1)+x):ℚ)+1)) ≤ 1 / ((i:ℚ)+1) := by
      calc
        _ ≤ ∑ _x ∈ range n, (1:ℚ) / (n * (↑(i+1):ℚ)) := by
          apply sum_le_sum
          intro x _
          apply div_le_div_of_nonneg_left zero_le_one (mul_pos pn pj)
          rw [Nat.cast_add (n*(i+1)) x, Nat.cast_mul]
          exact (le_add_of_nonneg_right (Nat.cast_nonneg x)).trans
            (le_add_of_nonneg_right zero_le_one)
        _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc,
              mul_div_mul_left _ _ pn.ne', Nat.cast_succ]
    unfold harmonic at ih ⊢
    rw [Nat.mul_succ, sum_range_add, sum_range_succ _ i, ← add_assoc]
    exact add_le_add ih block

theorem harmonic_mul (n m : ℕ) : harmonic (n*m) ≤ harmonic n + harmonic m :=
  (harmonic_mono (Nat.mul_le_mul_left n (Nat.le_succ m))).trans (harmonic_blocks n m)

theorem harmonic_pow (u t : ℕ) : harmonic (u^(t+1)) ≤ (↑(t+1):ℚ) * harmonic u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (harmonic_mul _ _).trans (add_le_add_left ih _)

theorem harmonic_200 (u : ℕ) : harmonic (u^200) ≤ 200 * harmonic u := by
  simpa only [show (↑(199+1 : ℕ) : ℚ) = 200 by norm_num] using harmonic_pow u 199

theorem harmonic_bound {k u : ℕ} (h : k ≤ u^200) : harmonic k ≤ 200 * harmonic u :=
  (harmonic_mono h).trans (harmonic_200 u)

#print axioms harmonic_bound
end E1189.Simple

