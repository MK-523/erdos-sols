import GainBounds

/-! Uniform discrete expansion. The full conclusion for irreducible covering
sets follows by instantiating the cost function and the gain sequence. -/
noncomputable section
namespace E1189.Second
open Finset Real Filter Topology
set_option maxHeartbeats 2000000

def amp (t : ℝ) (n : ℕ) : ℝ := √t / √(log n)
def correction (t b : ℝ) (n : ℕ) : ℝ :=
    (-(1/2)*log (log n) + (1/2)*log t + 11/6 - b/t)/log n
def scale (t : ℝ) (n : ℕ) : ℝ := amp t n*n*√(n:ℝ)
def main (t b : ℝ) (n : ℕ) : ℝ :=
  (4/3)*amp t n*n*√(n:ℝ)*(1+correction t b n)
def remainder (t : ℝ) (n : ℕ) : ℝ :=
  scale t n * (log (log n) / log n)^2

/-- The big-O estimate with an explicit quantifier on the constant. -/
def Formula (f : ℕ → ℝ) (t b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |f n - main t b n| ≤ C*remainder t n

theorem amp_info {t : ℝ} {n : ℕ} (ht : 0 < t) (hv : 0 < log n) :
    0 < amp t n ∧ amp t n ^ 2 = t*(1/log n) := by
  have h := Real.sqrt_pos_of_pos ht
  have h' := Real.sqrt_pos_of_pos hv
  refine ⟨div_pos h h',?_⟩
  rw [amp,div_pow,sq_sqrt ht.le,sq_sqrt hv.le,mul_one_div]

theorem eventual_scale {t C : ℝ} (ht : 0 < t)
    (hx : ∀ x : ℝ, 1 < x → log x ^ 6 ≤ √x*C) :
    ∀ᶠ n : ℕ in atTop,
      28*(log n)^2 + amp t n*(6+log n) ≤ amp t n*√(n:ℝ)*(1/log n)^2 ∧
      3*√(n:ℝ) ≤ amp t n*n := by
  filter_upwards [log_atTop.eventually (eventually_ge_atTop (C*(28+√t)/√t)),
    log_atTop.eventually (eventually_ge_atTop 24),eventually_ge_atTop 2] with n hc hv hn
  change 24 ≤ log n at hv
  have vp : 0 < log n := by linarith
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have e : amp t n * √(log n) = √t := div_mul_cancel₀ _ (Real.sqrt_pos_of_pos vp).ne'
  have hh := large_scale hv (sqrt_nonneg _) (sq_sqrt vp.le)
    (amp_info ht vp).1.le (sqrt_nonneg _) (sqrt_pos_of_pos ht) e (hx _ h1) hc
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hh
  exact hh

def offset (t b : ℝ) := 3-2*b/t+log t

theorem uniform {t b C D : ℝ} {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (hpow : ∀ x : ℝ, 1 < x → log x ^ 6 ≤ √x*D)
    (hm : ∀ n, Monotone (F n)) (hnn : ∀ n r, 0 ≤ F n r)
    (herr : ∀ᶠ n : ℕ in atTop, |f n - ∑ i ∈ range n, F n (i+1)| ≤ 28*n*(log n)^2)
    (hr : ∀ᶠ n : ℕ in atTop, RowBound root lg (F n) n (amp t n)
      (offset t b) (log (log n)) C) :
    Formula f t b := by
  refine ⟨C+41,by positivity,?_⟩
  filter_upwards [eventual_scale ht hpow, eventually_regular (offset t b),
    eventually_ge_atTop 2, herr,hr] with n hs hp hn he hl
  have hv : 0 < log n := log_pos (by exact_mod_cast (show 1<n by omega))
  have h := assemble root_data hp (amp_info ht hv).1.le hC
    (by omega : 1 ≤ n) (hm n) (hnn n) (fun _ hh => gap_bound hn hh) hl he hs.1
  unfold offset lg root err at h
  rw [scaled_coef] at h
  unfold main correction remainder scale
  convert h using 1
  ring

end E1189.Second
