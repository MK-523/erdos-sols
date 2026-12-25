import SharpTailSquares

/-! # A finite sieve from the second moment -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}


theorem first_lower (x : ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    (x:ℚ) * mu P ≤ (∑ n ∈ Icc 1 x, count P n) + P.card := by
  rw [first,mu,mul_sum]
  calc
    _ ≤ ∑ p ∈ P, (((x / p : ℕ):ℚ) + 1) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc,mul_one]
      exact floor_lower x (prime p hp).pos
    _ = _ := by simp [sum_add_distrib]

theorem second_upper (x : ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ Icc 1 x, (count P n)^2) ≤ (x:ℚ) * (mu P)^2 + x * mu P := by
  rw [second x prime]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((x:ℚ) * (1 / p) * (1 / q) +
        if p = q then (x:ℚ) * (1 / q) else 0) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases e : p = q
      · subst q
        rw [if_pos rfl,if_pos rfl,← mul_div_assoc (x:ℚ) 1 p,mul_one]
        exact (floor_upper x (prime p hp).pos).trans (le_add_of_nonneg_left
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg zero_le_one (Nat.cast_nonneg _))))
      · rw [if_neg e,if_neg e,add_zero,mul_assoc,div_mul_div_comm,one_mul,
          ← mul_div_assoc,mul_one,← Nat.cast_mul]
        exact floor_upper x (Nat.mul_pos (prime p hp).pos (prime q hq).pos)
    _ = _ := by
      rw [pow_two,← mul_assoc,mu,mul_sum P (fun p => 1/(p:ℚ)) (x:ℚ),sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [sum_add_distrib,sum_ite_eq,if_pos hp,mul_sum]

theorem variance (x : ℕ) (prime : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ Icc 1 x, (count P n - mu P)^2) ≤ ((x:ℚ)+2*P.card) * mu P := by
  have card : (Icc 1 x).card = x := by simp
  have identity :
      (∑ n ∈ Icc 1 x, (count P n - mu P)^2) =
        (∑ n ∈ Icc 1 x, (count P n)^2) - 2 * (∑ n ∈ Icc 1 x, count P n) * mu P + x * (mu P)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul,card]
  rw [identity]
  have low := mul_le_mul_of_nonneg_right (first_lower x prime) (mu_nn P)
  linarith only [low,second_upper x prime]

def absent (x : ℕ) (P : Finset ℕ) := (Icc 1 x).filter fun n => ∀ p ∈ P, ¬ p ∣ n

theorem absence (x : ℕ) (prime : ∀ p ∈ P, Nat.Prime p) (ne : P.Nonempty) :
    ((absent x P).card : ℚ) ≤ ((x:ℚ)+2*P.card) / mu P := by
  have hμ := mu_pos prime ne
  apply (le_div_iff₀ hμ).mpr
  apply le_of_mul_le_mul_right _ hμ
  rw [mul_assoc,← pow_two]
  calc
    _ = ∑ _n ∈ absent x P, (mu P)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ n ∈ absent x P, (count P n - mu P)^2 := by
      apply sum_congr rfl
      intro n hn
      have h : count P n = 0 :=
        sum_eq_zero fun p hp => if_neg ((mem_filter.mp hn).2 p hp)
      simp [h]
    _ ≤ ∑ n ∈ Icc 1 x, (count P n - mu P)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := variance x prime

#print axioms variance
#print axioms absence
end E1189.SharpTail
