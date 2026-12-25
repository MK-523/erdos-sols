import TenResult
import SharpLowerDensity
import SharpOmissions
import ArithmeticFormula
/-! # Unconditional end-to-end statements -/
namespace E1189
open Filter Topology
set_option maxHeartbeats 1000000

theorem ratio_upper_979 :
    ∀ᶠ k : ℕ in atTop, (leastModulus k:ℝ)/(k:ℝ) ≤ 979/100 := by
  obtain ⟨K,hK⟩ := Ten.simultaneous
  refine eventually_atTop.mpr ⟨K+1,fun k le => ?_⟩
  have e := (hK k (by omega)).minimum
  have hc : 100 * (leastModulus k:ℝ) ≤ 979 * (k:ℝ) := by
    exact_mod_cast (show 100 * leastModulus k ≤ 979 * k by omega)
  apply (div_le_iff₀ (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))).mpr
  linarith only [hc]

theorem ratio_sandwich :
    let r := fun k : ℕ => (leastModulus k:ℝ) / (k:ℝ)
    1/(1-Real.log 2) ≤ liminf r atTop ∧ liminf r atTop ≤ limsup r atTop ∧
    limsup r atTop ≤ 979/100 := by
  intro r
  have nn : ∀ᶠ k : ℕ in atTop, 0 ≤ r k :=
    Eventually.of_forall fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have low := isBoundedUnder_of_eventually_ge nn
  have high := isBoundedUnder_of_eventually_le ratio_upper_979
  exact ⟨FactorialSieve.lower_liminf, liminf_le_limsup high low,
    limsup_le_of_le low.isCoboundedUnder_flip ratio_upper_979⟩

theorem eventually_exact :
    ∀ᶠ k : ℕ in atTop, IsLeast (Largest k) (Narrow.solve k (979*k/100)) ∧
      Narrow.solve k (979*k/100) = ArithmeticIE.formula k := by
  obtain ⟨K,hK⟩ := Ten.simultaneous
  refine eventually_atTop.mpr ⟨max K 5,fun k le => ?_⟩
  have exactm := Narrow.solve_spec (by omega : 5 ≤ k) (hK k (by omega)).minimum
  exact ⟨exactm,exactm.unique (ArithmeticIE.formula_spec (by omega))⟩

theorem strict_loss :
    Tendsto (fun k : ℕ => (pool (leastModulus k)).card - k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨K,h⟩ := Sharp.unbounded_loss r
  refine eventually_atTop.mpr ⟨K,fun k hk => ?_⟩
  have := h k hk (leastModulus k) le_rfl
  omega

#print axioms ratio_sandwich
#print axioms strict_loss
#print axioms eventually_exact
end E1189
