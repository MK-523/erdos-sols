import Sieve

/-!
# The asymptotic lower bound as a rational cut

The lower rational cut for log 2 is represented by the right
Riemann sums for 1/t on [1,2]. No real-number library is needed.
The identification with the conventional real logarithm is
explained in the accompanying text.
-/

namespace E1189.FactorialSieve

def belowLogTwo (x : ℚ) : Prop := ∃ r : ℕ, 1 ≤ r ∧ x < harmonicBlock r

theorem small_error {d : ℚ} (hd : 0 < d) :
    ∃ s : ℕ, 2 ≤ s ∧ 9/(s:ℚ) < d := by
  let s := (9/d).ceil.toNat + 2
  have high : (9/d).ceil < (s:ℤ) := by unfold s; omega
  have mid : 9/d < (s:ℚ) := Rat.le_ceil.trans_lt (by exact_mod_cast high)
  have hs : 2 ≤ s := by unfold s; omega
  refine ⟨s, hs, (div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s))).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hd).mp mid

/-- Every positive rational c with 1-1/c in the lower cut of log 2
is an eventual lower bound on m(k)/(k+4). -/
theorem eventual_ratio {c : ℚ} (hc : 0 < c) (hcut : belowLogTwo (1 - 1/c)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, c * ((k:ℚ)+4) ≤ (leastModulus k:ℚ) := by
  obtain ⟨r,hr,h⟩ := hcut
  obtain ⟨s,hs,hsmall⟩ := small_error (sub_pos.mpr h)
  refine ⟨threshold r s,fun k hk => ?_⟩
  have hrat : 1 - harmonicBlock r + 9/(s:ℚ) ≤ 1/c := by linarith only [hsmall]
  have hmain := (lower_harmonic hr hs hk).trans
    (mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left hmain hc.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne',one_mul]

#print axioms eventual_ratio
end E1189.FactorialSieve
