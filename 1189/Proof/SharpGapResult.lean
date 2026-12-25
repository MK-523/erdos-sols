import SharpInverseGap
import SharpSqrtSmall
import SharpLogGap

noncomputable section
namespace E1189.SharpPool
open Filter Topology
set_option maxHeartbeats 1800000

theorem lower_powers (t : ℕ) (ht : 2 ≤ t) :
    ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*shift k)^(6*t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp sqrt_small
  refine eventually_atTop.mpr ⟨N + threshold t + 12,fun k hk => ?_⟩
  obtain ⟨p,q,_⟩ := inv_order (k:=k) (by omega)
  have e := lower_shift (k:=k) (by omega) (hN _ (by omega))
  apply (Nat.pow_le_pow_left (p.trans q) _).trans
  exact (correction ht (x:=poolInv k) (by omega)).trans (Nat.pow_le_pow_left e _)

theorem inverse_gap :
    Tendsto (fun k : ℕ => Real.log (poolInv k - primeInv k : ℕ) / Real.log k)
      atTop (𝓝 (2/3)) :=
  exponent_of_bounds (g:=shift) lower_powers upper_shift

theorem minimum_gap_powers (t : ℕ) (ht : 2 ≤ t) :
    ∀ᶠ k : ℕ in atTop, k^(4*t-4) ≤ (4*(leastModulus k - primeInv k))^(6*t) := by
  filter_upwards [lower_powers t ht,eventually_ge_atTop 5] with k h hk
  exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right (inv_order hk).2.2 _)) _)

theorem minimum_gap :
    2/3 ≤ liminf (fun k : ℕ => Real.log (leastModulus k - primeInv k : ℕ) / Real.log k)
      atTop :=
  liminf_of_bounds (g:=fun k => leastModulus k - primeInv k) minimum_gap_powers
    (linear_ceil.mono fun _ hk => (Nat.sub_le _ _).trans hk)

#print axioms inverse_gap
#print axioms minimum_gap
#print axioms minimum_gap_powers
end E1189.SharpPool
