import SharpLowerWindow
import Mathlib.Topology.Algebra.Ring.Real

namespace E1189
open Filter Topology

theorem fullWindow_iff_tendsto {a : ℝ} (ha : 0 < a)
    (hlo : ∀ c < 1/a, ∀ᶠ k : ℕ in atTop, c * ((k:ℝ)+4) < (leastModulus k:ℝ)) :
    FullWindow a ↔ Tendsto (fun k : ℕ => (leastModulus k:ℝ) / (k:ℝ)) atTop (𝓝 (1/a)) := by
  rw [tendsto_order]
  constructor
  · intro h
    refine ⟨?_,fun _ h' => h.upper ha h'⟩
    intro c hc
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hlo c hc)
    refine eventually_atTop.mpr ⟨K+1,fun k hk => ?_⟩
    by_cases hpos : 0 ≤ c
    · apply (lt_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr
      exact (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ) ≤ (k:ℝ)+4) hpos).trans_lt
        (hK k (by omega))
    · exact (lt_of_not_ge hpos).trans_le (by positivity)
  · exact fun h => fullWindow_of_upper h.2

#print axioms fullWindow_iff_tendsto
end E1189
