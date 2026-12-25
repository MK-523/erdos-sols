import SharpLowerExponent

namespace E1189.SharpPool
open Filter
set_option maxHeartbeats 1600000

/-- The additional loss eventually exceeds the square-root error incurred
when moving the endpoint across four nearby square-root intervals. -/
theorem sqrt_small : ∀ᶠ x : ℕ in atTop, 4*x.sqrt + 4 ≤ excess x := by
  refine eventually_atTop.mpr ⟨max (8^12) (max (64^3) (threshold 8)),fun x hx => ?_⟩
  obtain ⟨h8,cut⟩ := max_le_iff.mp hx
  have low : x^28 ≤ (excess x)^48 := (correction_exponent (by decide : 2 ≤ 8) cut).1
  have pos : 1 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have sq : x.sqrt^2 ≤ x := by rw [pow_two]; exact Nat.sqrt_le _
  apply (show 4*x.sqrt + 4 ≤ 8*x.sqrt by omega).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 48 ≠ 0)).mp
  calc
    _ = (8^12)^4 * (x.sqrt^2)^24 := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ x^4 * x^24 := Nat.mul_le_mul (Nat.pow_le_pow_left h8 _) (Nat.pow_le_pow_left sq _)
    _ = x^28 := (pow_add x 4 24).symm
    _ ≤ _ := low

#print axioms sqrt_small
end E1189.SharpPool
