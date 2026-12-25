import MainBasis
import SparseLimit
import AllPeriods

/-! Final statements against the original set of irreducible integer covers.
The sharper closed-form expansion in the accompanying note has a separate
written proof. No asymptotic hypothesis is used for the results below. -/
noncomputable section
namespace E1189.Results
open Finset Filter Topology Real

def I (n : ℕ) := {S : Finset ℕ | Irred S ∧ S.card = n}.ncard

theorem original (n : ℕ) : I n = numberOfSets n := (exact_count n).symm

theorem minimum (n x : ℕ) :
    IsLeast (Largest n) x ↔ 5 ≤ n ∧ x = Hyper.divisorMinimum n :=
  Hyper.divisorMinimum_spec n x

theorem count (n : ℕ) : I n = Hyper.divisorSum n 0 :=
  (original n).trans (Hyper.exact_divisorSum n).symm

theorem estimate {n : ℕ} (h : 10 ≤ n) :
    Scale.approximation n - 28*n*log n ≤ log (I n) ∧
    log (I n) ≤ Scale.approximation n + 25*n*(log n)^2 := by
  rw [original,← Scale.computable_area]
  exact ⟨Scale.lower h,Scale.upper h⟩

theorem log_precision (a : ℕ) :
    Tendsto (fun n : ℕ =>
      |log (I n) - Scale.approximation n| * (log n)^a / Scale.approximation n)
      atTop (𝓝 0) := by
  simp_rw [original]
  exact Scale.area_ratio a

theorem absolute_precision (a : ℕ) :
    Tendsto (fun n : ℕ =>
      |log (I n) - Scale.approximation n| * (log n)^a / ((n:ℝ) * √(n:ℝ)))
      atTop (𝓝 0) := by
  simp_rw [original,← Scale.computable_area]
  exact Scale.beyond_logs a

theorem relative_error {n : ℕ} (hn : 10 ≤ n) :
    Window.count n ≤ I n ∧ (I n - Window.count n) * 2^n ≤ I n := by
  rw [original]
  exact ⟨(Window.sandwich hn).2,(Nat.le_div_iff_mul_le (by positivity)).mp (Window.simple_error hn)⟩

theorem relative :
    Tendsto (fun n => (I n:ℝ) / Window.count n) atTop (𝓝 1) := by
  simp_rw [original]
  exact Window.equivalent

theorem sparse_error :
    ∀ᶠ n : ℕ in atTop, Window.sparse n ≤ I n ∧
      (I n - Window.sparse n) * 2^n ≤ I n := by
  filter_upwards [Window.bounds, Window.sparse_error] with n u v
  rw [original]
  exact ⟨u.2,v⟩

theorem sparse_equivalent :
    Tendsto (fun n => (I n:ℝ) / Window.sparse n) atTop (𝓝 1) := by
  simp_rw [original]
  exact Window.sparse_equivalent

theorem thinning :
    Tendsto (fun n => log ((Window.candidates n).card+1:ℝ) /
      log ((Hyper.periods n).card:ℝ)) atTop (𝓝 0) := by
  have lim := (Window.candidates_limit 1).const_mul 16
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop 100] with n hn
    have h := Hyper.period_growth hn
    have pos : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
    have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (Scale.logs (by omega : 10 ≤ n)).1
    have nn : 0 < log ((Hyper.periods n).card:ℝ) := by
      by_contra! he
      have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num : (0:ℝ) ≤ 16) he) hl.le
      linarith
    exact div_nonneg (log_nonneg (by simp)) nn.le
  filter_upwards [eventually_ge_atTop 100] with n hn
  have h := Hyper.period_growth hn
  have pos : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one (Scale.logs (by omega : 10 ≤ n)).1
  have nn : 0 < log ((Hyper.periods n).card:ℝ) := by
    by_contra! he
    have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ) ≤ 16) he) hl.le
    linarith
  rw [pow_one,← mul_div_assoc,div_le_div_iff₀ nn pos]
  have a : 0 ≤ log ((Window.candidates n).card+1:ℝ) := Real.log_nonneg (by simp)
  linarith only [mul_le_mul_of_nonneg_left h a]

#print axioms minimum
#print axioms count
#print axioms estimate
#print axioms log_precision
#print axioms absolute_precision
#print axioms relative_error
#print axioms relative
#print axioms sparse_error
#print axioms sparse_equivalent
#print axioms thinning

end E1189.Results
