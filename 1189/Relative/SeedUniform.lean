import SeedLimit

/-! A quantitative variant of the almost-everywhere result. -/
namespace E1189.SeedLimit
open MeasureTheory Filter
open scoped ENNReal

/-- Probability that the same seed fails at any size at or above the cutoff. -/
theorem uniform_failure (m : ℕ → ℕ) (B : ℕ → Finset ℕ) (N : ℕ)
    (hm : ∀ n ≥ N, 0 < m n)
    (hB : ∀ n ≥ N, ((B n).card : ℝ) * 2^n ≤ (m n : ℝ)) :
    volume {a : ℝ | a ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n ≥ N, ⌊a * m n⌋₊ ∈ B n} ≤
    ENNReal.ofReal (2 / 2^N) := by
  let bad (n : ℕ) := {a : ℝ | a ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊a * m n⌋₊ ∈ B n}
  have hsub : {a : ℝ | a ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n ≥ N, ⌊a * m n⌋₊ ∈ B n} ⊆
      ⋃ i, bad (N + i) := by
    rintro a ⟨ha,n,hn,hb⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact Set.mem_iUnion.mpr ⟨i,ha,hb⟩
  have hbound (i : ℕ) : volume (bad (N + i)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ)^N * (1 / 2 : ℝ)^i) := by
    have hn := hm (N+i) (by omega)
    have hp : 0 < (m (N+i) : ℝ) := Nat.cast_pos.mpr hn
    apply (volume_bad _ _ hn).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← pow_add, one_div_pow, div_le_div_iff₀ hp (by positivity), one_mul]
    exact hB _ (by omega)
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum hbound).trans
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, one_div_pow,
      div_mul_eq_mul_div, one_mul]

/-- A single seed works at all sizes starting with ten. -/
theorem exists_uniform (m : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hm : ∀ n ≥ 10, 0 < m n)
    (hB : ∀ n ≥ 10, ((B n).card : ℝ) * 2^n ≤ (m n : ℝ)) :
    ∃ a ∈ Set.Ico (0:ℝ) 1, ∀ n ≥ 10, ⌊a * m n⌋₊ ∉ B n := by
  by_contra! h
  have hsub : Set.Ico (0:ℝ) 1 ⊆
      {a : ℝ | a ∈ Set.Ico (0:ℝ) 1 ∧ ∃ n ≥ 10, ⌊a * m n⌋₊ ∈ B n} :=
    fun _ ha => ⟨ha,h _ ha⟩
  have he := (measure_mono hsub).trans (uniform_failure m B 10 hm hB)
  rw [Real.volume_Ico] at he
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1 - 0)).mpr
    (by norm_num))) he

end E1189.SeedLimit
