import AlmostSure1189
import Median1189
import Catalog1189

/-!
# A relative asymptotic from local tests on a progression

The first expression uses one fixed real seed at all sizes. The second
is deterministic and takes a median over seeds. The bound on the number
of probes is for one progression, not for the full median.
-/
noncomputable section
namespace E1189.Sampling
open Filter Topology MeasureTheory

theorem deterministic :
    Tendsto (fun n => median n / (Results.I n : ℝ)) atTop (𝓝 1) := by
  apply ratio_limit
  filter_upwards [eventually_ge_atTop 10] with n hn
  exact median_error hn

theorem relative :
    Tendsto (fun n => (Results.I n : ℝ) / median n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using deterministic.inv₀ one_ne_zero

theorem relative_ae :
    ∀ᵐ a : ℝ ∂volume, a ∈ Set.Ico (0:ℝ) 1 →
      Tendsto (fun n => (Results.I n : ℝ) / mainTerm a n) atTop (𝓝 1) := by
  filter_upwards [ae_equivalent] with a ha
  intro h
  simpa only [inv_div,inv_one] using (ha h).inv₀ one_ne_zero

theorem catalog :
    Tendsto (fun n => Real.log (trials n : ℝ) / Real.log (Catalog.count n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (Catalog.count n : ℝ) / median n) atTop (𝓝 1) ∧
    (∀ᵐ a : ℝ ∂volume, a ∈ Set.Ico (0:ℝ) 1 →
      Tendsto (fun n => (Catalog.count n : ℝ) / mainTerm a n) atTop (𝓝 1)) := by
  simp_rw [Catalog.count_eq]
  exact ⟨trials_small,relative,relative_ae⟩

#print axioms targets_card
#print axioms seed_bound
#print axioms sample_error
#print axioms uniform_error
#print axioms all_sizes
#print axioms ae_error
#print axioms median_error
#print axioms trials_small
#print axioms deterministic
#print axioms relative
#print axioms relative_ae
#print axioms catalog
end E1189.Sampling

