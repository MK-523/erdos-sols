import Probe
import SeedUniform

/-! Relative precision for the count itself, with one real parameter
held fixed across sizes. There is no independence assumption across n. -/

noncomputable section
namespace E1189.Sampling
open Filter Topology MeasureTheory
open scoped ENNReal

def bins (n : ℕ) := (modulus n)^2

def mainTerm (a : ℝ) (n : ℕ) : ℝ :=
  sample n ⌊a * bins n⌋₊

theorem bins_pos (n : ℕ) : 0 < bins n := pow_pos (grid_pos _ _) _

theorem cell_lt {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (n : ℕ) :
    ⌊a * bins n⌋₊ < bins n := by
  have hn : 0 < (bins n:ℝ) := Nat.cast_pos.mpr (bins_pos n)
  apply (Nat.floor_lt (mul_nonneg ha.1 hn.le)).mpr
  simpa using mul_lt_mul_of_pos_right ha.2 hn

theorem mainTerm_error {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) {n : ℕ} (hn : 10 ≤ n)
    (hg : ⌊a * bins n⌋₊ ∉ exceptional n) :
    |mainTerm a n / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n :=
  sample_error hn (cell_lt ha n) hg

theorem uniform_error {N : ℕ} (hN : 10 ≤ N) :
    volume {a : ℝ | a ∈ Set.Ico (0:ℝ) 1 ∧ ∃ n ≥ N,
      |mainTerm a n / (Results.I n : ℝ) - 1| > 1 / (2:ℝ)^n} ≤ ENNReal.ofReal (2 / 2^N) := by
  apply le_trans _ (SeedLimit.uniform_failure bins exceptional N
    (fun n _ => bins_pos n) (fun _ hn => seed_bound (hN.trans hn)))
  apply measure_mono
  rintro a ⟨ha,n,hn,h⟩
  exact ⟨ha,n,hn,Classical.byContradiction fun hg => h.not_ge (mainTerm_error ha (hN.trans hn) hg)⟩

theorem all_sizes :
    ∃ a ∈ Set.Ico (0:ℝ) 1, ∀ n ≥ 10,
      |mainTerm a n / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n := by
  obtain ⟨a,ha,he⟩ := SeedLimit.exists_uniform bins exceptional
    (fun n _ => bins_pos n) (fun _ hn => seed_bound hn)
  exact ⟨a,ha,fun n hn => mainTerm_error ha hn (he n hn)⟩

theorem ae_error :
    ∀ᵐ a : ℝ ∂volume, a ∈ Set.Ico (0:ℝ) 1 → ∀ᶠ n : ℕ in atTop,
      |mainTerm a n / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n := by
  have hb : ∀ᶠ n : ℕ in atTop, ((exceptional n).card : ℝ) * 2^n ≤ (bins n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10] with n hn
    exact seed_bound hn
  filter_upwards [SeedLimit.ae_good bins exceptional (Eventually.of_forall bins_pos) hb] with a ha
  intro h
  filter_upwards [ha h,eventually_ge_atTop 10] with n hg hn
  exact mainTerm_error h hn hg

theorem ratio_limit {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, |f n / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n) :
    Tendsto (fun n => f n / (Results.I n : ℝ)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ => 1 / (2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,hzero.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq]
  exact hn.trans_lt he

theorem ae_equivalent :
    ∀ᵐ a : ℝ ∂volume, a ∈ Set.Ico (0:ℝ) 1 →
      Tendsto (fun n => mainTerm a n / (Results.I n : ℝ)) atTop (𝓝 1) := by
  filter_upwards [ae_error] with a ha
  exact fun h => ratio_limit (ha h)

#print axioms uniform_error
#print axioms all_sizes
#print axioms ae_equivalent
#print axioms trials_small
end E1189.Sampling

