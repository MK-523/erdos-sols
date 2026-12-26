import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
A single real seed can be reused at all sizes. Each bad index cuts out
at most one interval of length 1/m, so independence across sizes is unnecessary.
-/
namespace E1189.SeedLimit
open MeasureTheory Filter
open scoped ENNReal

/-- A finite set of bad indices occupies at most its fraction of the seed interval. -/
theorem volume_bad (m : ℕ) (B : Finset ℕ) (hm : 0 < m) :
    volume {a : ℝ | a ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊a * m⌋₊ ∈ B} ≤
      ENNReal.ofReal ((B.card : ℝ) / m) := by
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let cell (i : ℕ) := Set.Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m)
  have hcell (i : ℕ) : volume (cell i) = ENNReal.ofReal (1 / (m : ℝ)) := by
    unfold cell
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left]
  have hsub : {a : ℝ | a ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊a * m⌋₊ ∈ B} ⊆ ⋃ i ∈ B, cell i := by
    rintro a ⟨ha, hi⟩
    refine Set.mem_iUnion₂.mpr ⟨_, hi, ?_⟩
    exact ⟨(div_le_iff₀ hpos).mpr (Nat.floor_le (mul_nonneg ha.1 hpos.le)),
           (lt_div_iff₀ hpos).mpr (Nat.lt_floor_add_one _)⟩
  apply (measure_mono hsub).trans
  apply (measure_biUnion_finset_le B cell).trans
  simp only [hcell, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← mul_div_assoc, mul_one]

/-- Borel-Cantelli for ranks obtained by scaling one uniformly chosen seed.
Only eventual bounds are needed, and no independence in n is assumed. -/
theorem ae_good (m : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hB : ∀ᶠ n in atTop, ((B n).card : ℝ) * 2^n ≤ (m n : ℝ)) :
    ∀ᵐ a : ℝ ∂volume, a ∈ Set.Ico (0 : ℝ) 1 → ∀ᶠ n in atTop, ⌊a * m n⌋₊ ∉ B n := by
  let good (n : ℕ) := 0 < m n ∧ ((B n).card : ℝ) * 2^n ≤ (m n : ℝ)
  let bad (n : ℕ) := {a : ℝ | good n ∧ a ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊a * m n⌋₊ ∈ B n}
  have hbound (n : ℕ) : volume (bad n) ≤ ENNReal.ofReal ((1 / 2 : ℝ)^n) := by
    by_cases h : good n
    · have hp : 0 < (m n : ℝ) := Nat.cast_pos.mpr h.1
      simp only [bad, h, true_and]
      apply (volume_bad _ _ h.1).trans
      apply ENNReal.ofReal_le_ofReal
      rw [one_div_pow, div_le_div_iff₀ hp (by positivity), one_mul]
      exact h.2
    · simp [bad, h]
  have hs : (∑' n : ℕ, volume (bad n)) ≠ ∞ :=
    ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hs] with a ha
  intro haI
  filter_upwards [ha, hm, hB] with n han hmn hBn
  exact fun hi => han ⟨⟨hmn, hBn⟩, haI, hi⟩

end E1189.SeedLimit
