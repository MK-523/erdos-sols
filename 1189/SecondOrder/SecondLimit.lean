import SecondEstimate

/-! A normalization that isolates the constant in the second-order term. -/
noncomputable section
namespace E1189.Second
open Real Filter Topology
set_option maxHeartbeats 1000000

def constant (t b : ℝ) : ℝ := log t/2 + 11/6 - b/t

def centered (f : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
    log n * (f n / ((4/3)*scale t n) - 1) + log (log n)/2

private theorem isolate {x v w b s C : ℝ}
    (hv : 0 < v) (hs : 0 < s)
    (h : |x - (4/3)*s*(1+(-w/2+b)/v)| ≤ C*(s*(w/v)^2)) :
    |v*(x/((4/3)*s)-1)+w/2 - b| ≤ (3/4)*C*w^2/v := by
  have e : v*(x/((4/3)*s)-1)+w/2 - b =
      (v/((4/3)*s))*(x - (4/3)*s*(1+(-w/2+b)/v)) := by
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < v/((4/3)*s))]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ v/((4/3)*s))).trans
  exact le_of_eq (by field_simp)

theorem normalized {t b : ℝ} {f : ℕ → ℝ} (ht : 0 < t) (hf : Formula f t b) :
    Tendsto (centered f t) atTop (𝓝 (constant t b)) := by
  obtain ⟨C,hC,he⟩ := hf
  have lim : Tendsto (fun n : ℕ => 27*C / log (log n)) atTop (𝓝 0) :=
    loglog_atTop.const_div_atTop (27*C)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he, log_atTop.eventually (eventually_ge_atTop 1),
    loglog_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2,
    lim.eventually (gt_mem_nhds hε)] with n hm h1 h2 hn hεn
  change 1 ≤ log n at h1
  change 1 ≤ log (log n) at h2
  have hv : 0 < log n := by linarith
  have hw : 0 < log (log n) := by linarith
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hs : 0 < scale t n := by
    unfold scale amp
    positivity
  have m : main t b n =
      (4/3)*scale t n*(1+(-log (log n)/2+constant t b)/log n) := by
    unfold main correction scale constant
    ring
  rw [m,remainder] at hm
  rw [Real.dist_eq]
  refine (isolate hv hs hm).trans_lt (lt_of_le_of_lt ?_ hεn)
  have z := PrimeKernel.log_pow_growth _ h1 3 (by decide)
  norm_num at z
  rw [div_le_div_iff₀ hv hw]
  linarith only [mul_le_mul_of_nonneg_left z hC, mul_nonneg hC hv.le]

#print axioms normalized
end E1189.Second
