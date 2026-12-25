import ShortCode

/-! Exponential versions of the schedule bound, including a per-system divisor cap. -/
noncomputable section
namespace E1189.Short
open Finset

private theorem packed_exp {n L A : ℕ} {g : Fin n → ℕ} {f : Fin n → ℝ}
    (h : A ≤ (n+2)^(3*n+3*n*L) * ∏ j : Fin n, g j)
    (b : ∀ j, (g j : ℝ) ≤ Real.exp (f j)) :
    (A : ℝ) ≤ Real.exp ((3*(n:ℝ)+3*n*L) * Real.log ((n:ℝ)+2) + ∑ j : Fin n, f j) := by
  apply (Nat.cast_le.mpr h).trans
  rw [Real.exp_add,Real.exp_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  rw [show 3*(n:ℝ)+3*n*L = ↑(3*n+3*n*L : ℕ) by push_cast; rfl,
    Real.exp_nat_mul,Real.exp_log (by positivity)]
  push_cast
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => b j))
    (by positivity)

theorem packed_real {n L : ℕ} {F : Finset (Finset ℕ)} (h : ∀ S ∈ F, Packed n L S) :
    (F.card : ℝ) ≤ Real.exp ((3*(n:ℝ)+3*n*L) * Real.log ((n:ℝ)+2) +
      ∑ j : Fin n, (Envelope.value (n+1) (j.val+1) + Envelope.error (n+1) 2)) := by
  exact packed_exp (packed_upper h) fun j => budgetMax_bound n (j.val+1)

theorem packed_real_capped {n L D : ℕ} {F : Finset (Finset ℕ)}
    (h : ∀ S ∈ F, Packed n L S)
    (hD : ∀ S ∈ F, ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D) :
    (F.card : ℝ) ≤ Real.exp ((3*(n:ℝ)+3*n*L) * Real.log ((n:ℝ)+2) +
      ∑ j : Fin n, min (Envelope.value (n+1) (j.val+1) + Envelope.error (n+1) 2)
        (Real.log D)) := by
  apply packed_exp (packed_upper_capped h hD)
  intro j
  rw [Nat.cast_min,Real.exp_monotone.map_min]
  apply min_le_min (budgetMax_bound n (j.val+1))
  rcases Nat.eq_zero_or_pos D with hD|hD
  · simp [hD]
  · exact (Real.exp_log (Nat.cast_pos.mpr hD)).symm.le

#print axioms packed_real
#print axioms packed_real_capped
end E1189.Short
