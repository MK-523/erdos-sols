import Large
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Elementary estimates for freezing the denominator at log n. -/
noncomputable section
namespace E1189.Second
open Real Filter Topology
set_option maxHeartbeats 1200000

def root (n : ℕ) : ℝ := √(n:ℝ)
def lg (n : ℕ) : ℝ := log n

theorem root_data : Moments.Data root lg where
  nn r := sqrt_nonneg _
  sq r := sq_sqrt (Nat.cast_nonneg _)
  sign r := by
    rcases r with _|r
    · simp [lg]
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos r)
  mono := by
    intro r s hrs
    rcases r with _|r
    · rcases s with _|s
      · exact le_rfl
      · simpa [lg] using (Real.log_nonneg
          (by exact_mod_cast Nat.succ_pos s : (1:ℝ) ≤ ((s+1:ℕ):ℝ)))
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hrs)
  upper r := by
    rcases r with _|r
    · simp
    · have hp : (0:ℝ) < (↑(r+1:ℕ):ℝ) := by positivity
      have hb := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < ↑(r+1:ℕ)+1 by positivity) hp)
      rw [Real.log_div (by positivity) hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at hb
      unfold lg
      simp only [Nat.cast_succ] at hb ⊢
      linarith only [hb]
  lower r hr := by
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
    have hq : (0:ℝ) < (r:ℝ)+1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne',le_sub_iff_add_le,le_div_iff₀ hq] at hb
    unfold lg
    rw [Nat.cast_succ]
    linarith only [hb]

theorem gap_bound {n r : ℕ} (hn : 1 < n) (hr : 1 ≤ r)
    (h : (n:ℝ)*(1/log n)^2 ≤ (r:ℝ)) :
    log n - log r ≤ 2*log (log n) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have vp : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hh := Real.log_le_log (div_pos np rp) (log_gap vp rp h)
  rw [Real.log_div np.ne' rp.ne', Real.log_pow] at hh
  norm_num at hh
  linarith only [hh]

theorem log_atTop : Tendsto lg atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_atTop : Tendsto (fun n : ℕ => log (lg n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

theorem eventually_regular (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, Regular c (lg n) (log (lg n)) := by
  filter_upwards [log_atTop.eventually (eventually_ge_atTop (32^2:ℝ)),
    loglog_atTop.eventually (eventually_ge_atTop 1),
    loglog_atTop.eventually (eventually_ge_atTop |c|)] with n hv hw hc
  refine ⟨by linarith,hw,?_,hc⟩
  have hp : 0 < lg n := by linarith
  have hs := sq_sqrt hp.le
  have hu : 32 ≤ √(lg n) := by nlinarith [sqrt_nonneg (lg n)]
  have he := Real.log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  have hx := Real.log_pow (√(lg n)) 2
  rw [hs] at hx
  norm_num at hx
  linarith only [hs,hx,he,mul_nonneg (sub_nonneg.mpr hu) (sqrt_nonneg (lg n))]

end E1189.Second
