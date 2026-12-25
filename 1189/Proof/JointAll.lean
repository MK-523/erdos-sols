import SharpAll
import JointLimit

/-! # Erdős 1189. Exact specification and sharp asymptotic for the minimum -/
namespace E1189
open Filter Topology
theorem minimum_asymptotic :
    (∀ k : ℕ, 5 ≤ k → IsLeast (Largest k) (leastModulus k)) ∧
    Tendsto (fun k : ℕ => (leastModulus k : ℝ) / k) atTop (𝓝 (1 / (1 - Real.log 2))) :=
  ⟨exact_minimum,sharp_limit⟩

theorem any_minimum (m : ℕ → ℕ) (spec : ∀ k, 5 ≤ k → IsLeast (Largest k) (m k)) :
    Tendsto (fun k : ℕ => (m k : ℝ) / k) atTop (𝓝 (1 / (1 - Real.log 2))) := by
  apply sharp_limit.congr'
  filter_upwards [eventually_ge_atTop 5] with k hk
  rw [(spec k hk).unique (exact_minimum k hk)]

theorem sharp_single_sum {c : ℝ} (hc : 1/(1-Real.log 2) < c) :
    ∀ᶠ k : ℕ in atTop, ArithmeticIE.extractHeight k ⌊c*k⌋₊ = leastModulus k := by
  filter_upwards [sharp_limit.eventually (gt_mem_nhds hc),eventually_ge_atTop 5] with k h big
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact ArithmeticIE.extract_eq big (Nat.le_floor ((div_lt_iff₀ kp).mp h).le)

#print axioms exact_single
#print axioms physical_rows
#print axioms dense_rows
#print axioms minimum_asymptotic
#print axioms any_minimum
#print axioms sharp_single_sum
#print axioms sublinear_deficit
end E1189
