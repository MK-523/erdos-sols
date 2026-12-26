import LogScales

/-! Absolute convergence of the gain moments and truncation for the dual estimate.
We state the calculation for any gains with the elementary reciprocal bounds. -/
noncomputable section
namespace E1189.Second
open Finset Real Filter Topology
set_option maxHeartbeats 1500000

def radius (j : ℕ) : ℝ := √((j:ℝ)+1)
def logsOf (g : ℕ → ℝ) (j : ℕ) := log (g j)

theorem radius_sq (j : ℕ) : radius j ^ 2 = (j:ℝ)+1 :=
  Real.sq_sqrt (by positivity)
theorem radius_ge (j : ℕ) : 1 ≤ radius j := by
  have e : 0 ≤ radius j := sqrt_nonneg _
  nlinarith [radius_sq j, Nat.cast_nonneg (α:=ℝ) j]

theorem gain_control {g : ℕ → ℝ} (hp : ∀ j, 0 < g j) (hu : ∀ j, g j ≤ 1/((j:ℝ)+1))
    {C : ℝ} (hC : 0 ≤ C) (hx : ∀ x : ℝ, 1 < x → log x ^ 3 ≤ √x*C) :
    Gains g (logsOf g) radius (6*(1+C)) := by
  have hg : ∀ j, g j ≤ 1 := by
    intro j
    exact (hu _).trans ((div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr (by simp))
  have hs : ∀ j, log (g j) ≤ 0 := fun j => Real.log_nonpos (hp j).le (hg j)
  refine ⟨hp,hs,radius_ge,by positivity,?_⟩
  intro j
  have p := hp j
  have hR := radius_ge j
  have hy : (√((g j)⁻¹))^2*g j = 1 := by rw [sq_sqrt (by positivity),inv_mul_cancel₀ p.ne']
  have hxj : |logsOf g j|^3 ≤ √((g j)⁻¹)*C := by
    unfold logsOf
    rw [abs_of_nonpos (hs j),← Real.log_inv]
    rcases (hg j).eq_or_lt with he|he
    · rw [he,inv_one,log_one]
      simpa using hC
    exact hx _ (one_lt_inv₀ p |>.mpr he)
  have hw : g j * radius j ^ 2 ≤ 1 := by
    rw [radius_sq]; exact (le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp (hu j)
  have m := point_moment hR (abs_nonneg _) (Real.sqrt_nonneg _) p hC hw hy hxj
  have r := reciprocal_step hR (zero_le_one.trans (radius_ge (j+1)))
    (by rw [radius_sq, radius_sq, Nat.cast_succ])
  refine m.trans ?_
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ 1+C by positivity)]

variable {g : ℕ → ℝ} {B : ℝ}

/-- The supremum definition agrees with the limit of conventional partial sums. -/
theorem series {f : ℕ → ℝ} (hb : 0 ≤ B) (hn : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ B*(1/radius j-1/radius (j+1))) :
    Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 (total f)) := by
  have he := partial_bounds hb radius_ge hn hf
  apply tendsto_atTop_ciSup
  · intro m n h
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => hn j
  · refine ⟨total f, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (he n).1

theorem tau_series (h : Gains g (logsOf g) radius B) :
    Tendsto (fun n => ∑ j ∈ range n, g j ^ 2) atTop (𝓝 (tau g)) :=
  series h.nn (fun j => sq_nonneg _) h.sq_le

theorem beta_series (h : Gains g (logsOf g) radius B) :
    Tendsto (fun n => ∑ j ∈ range n, g j ^ 2 * log (g j)) atTop (𝓝 (beta g (logsOf g))) := by
  have l := series h.nn
    (fun j => mul_nonneg (sq_nonneg (g j)) (neg_nonneg.mpr (h.sign j))) h.log_le
  simpa only [beta,logsOf,mul_neg,sum_neg_distrib,neg_neg] using l.neg

def boundM (g : ℕ → ℝ) (B : ℝ) := (B/radius 0)/tau g

theorem eventual_moments (h : Gains g (logsOf g) radius B)
    {C : ℝ} (hx : ∀ x : ℝ, 1 < x → log x ^ 3 ≤ √x*C) :
    ∀ᶠ n : ℕ in atTop, Dual.momentConditions g Real.log n (tau g)
      (beta g (logsOf g)) (1/log n) (boundM g B) := by
  let T := tailConstant g (logsOf g) B
  have hT : 0 ≤ T := by
    have hp := h.tau_pos
    have hn := h.nn
    unfold T tailConstant
    positivity
  filter_upwards [log_atTop.eventually (eventually_ge_atTop (C*T)),
    eventually_ge_atTop 2] with n hm hn
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h2 : √(n:ℝ) ≤ radius (n+1) := by
    unfold radius
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_succ]
    linarith
  exact moment_input h n (truncation (Real.log_pos h1) (Real.sqrt_nonneg _) h2 hT (hx _ h1) hm)

end E1189.Second
