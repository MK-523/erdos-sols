import WideInstance
import Certificate

/-! # Lower estimates for harmonic sums at powers -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain Chain.Digits
open scoped Classical
set_option exponentiation.threshold 80000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {u r k n : ℕ}

theorem harm_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  sum_nonneg fun _ _ => div_nonneg zero_le_one
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)

private theorem harm_mono (h : k ≤ n) : harmonic k ≤ harmonic n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ =>
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one))

private theorem harm_step (n : ℕ) : harmonic (n+1) = harmonic n + 1 / ((n:ℚ)+1) := by
  rw [harmonic,harmonic,sum_range_succ]

theorem harm_chunks_lower (hu : 0 < u) (hn : 0 < n) :
    harmonic u + harmonic n ≤ harmonic (u*n) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have step : 1 / ((n:ℚ)+1) ≤ ∑ i ∈ range u, 1 / ((↑(u*n+i):ℚ)+1) := by
      calc
        _ = ∑ _ ∈ range u, (1:ℚ) / ((u:ℚ) * (n+1)) := by
          rw [sum_const,card_range,nsmul_eq_mul,mul_one_div]
          exact (mul_div_mul_left _ _ (Nat.cast_pos.mpr hu).ne').symm.trans
            (by rw [mul_one])
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          apply div_le_div_of_nonneg_left zero_le_one
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
          rw [mul_add,mul_one,Nat.cast_add,Nat.cast_mul,add_assoc]
          exact add_le_add_right (by exact_mod_cast (mem_range.mp hi : i+1 ≤ u)) _
    rw [Nat.mul_succ,harm_step]
    unfold harmonic at *
    rw [sum_range_add]
    linarith only [step,ih]

theorem harm_power_lower (hu : 0 < u) (r : ℕ) :
    1 + (r:ℚ)*(harmonic u - 1) ≤ harmonic (u^r) := by
  induction r with
  | zero => simp [harmonic]
  | succ r ih =>
    rw [Nat.cast_succ,pow_succ']
    have h := harm_chunks_lower hu (show 0 < u^r from Nat.pow_pos hu)
    linarith only [h,ih]

theorem harmonic_huge (h : Huge u) : 1000 ≤ harmonic u := by
  have p : 2^2000 ≤ u :=
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 40000) 2000).trans
      (Nat.pow_le_pow_right (by decide) (show 2000 ≤ 2*40000 by decide))).trans h.enough
  apply le_trans _ (harm_mono p)
  apply le_trans _ (harm_power_lower (show 0 < 2 by decide) 2000)
  have ht : harmonic 2 = 3/2 := by norm_num [harmonic,sum_range_succ]
  rw [ht]
  norm_num

theorem harmonic_band (h : Huge u) (r : ℕ) :
    999 / 1000 * r * harmonic u ≤ harmonic (u^r) := by
  have prod := mul_le_mul_of_nonneg_left (harmonic_huge h) (Nat.cast_nonneg (α:=ℚ) r)
  linarith only [harm_power_lower h.pos r,prod]

#print axioms harmonic_band
end E1189.Wide
