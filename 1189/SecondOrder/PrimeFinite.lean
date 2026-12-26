import PrimeMoments
import PrimeShift

/-!
A second order approximation using only the largest Chebyshev discrepancy
on initial intervals. Multiplication by L³ permits an exact polynomial
identity, so the endpoint at the integer 1 needs no exceptional case.
-/
noncomputable section
namespace E1189.PrimeKernel
open Finset
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def window (u L : ℝ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  wt u i * (L^2 + L * b i + (b i)^2)

def rem (u : ℝ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  wt u i * (b i^2 + flag i * b i^3)

variable {u L D : ℝ} {n : ℕ} {a b : ℕ → ℝ}

theorem bound_window (s : Segment u n) (h : Differences n b) (hl : 1 ≤ L)
    (hb : b 0 = L) (ha : ∀ i ≤ n, |total a i| ≤ D) :
    |total (fun i => a i * window u L b i) n| ≤ D * (3*L^2) := by
  have ld : 0 ≤ L := by linarith only [hl]
  have nn : 0 ≤ window u L b n := by
    have := h.nn n le_rfl
    exact mul_nonneg (s.wt_nn n le_rfl) (by positivity)
  have mono : ∀ i < n, window u L b (i+1) ≤ window u L b i := by
    intro i hi
    have hv := h.nn (i+1) hi
    apply mul_le_mul (s.wt_mono i) _ (by positivity) (s.wt_nn i hi.le)
    have he := h.mono i hi
    nlinarith only [mul_le_mul_of_nonneg_left he ld,mul_self_le_mul_self hv he]
  have h₀ : window u L b 0 ≤ 3*L^2 := by
    unfold window
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right (s.wt_le 0) (sq_nonneg L)]
  exact (abel_bound ha nn mono).trans (mul_le_mul_of_nonneg_left h₀
    ((abs_nonneg _).trans (ha n le_rfl)))

theorem bound_rem (s : Segment u n) (h : Differences n b) :
    0 ≤ total (rem u b) n ∧ total (rem u b) n ≤ 8*u := by
  constructor
  · apply sum_nonneg
    intro i hi
    have he := Nat.le_of_lt_succ (mem_range.mp hi)
    have hn := h.nn i he
    have hp := (flag_bounds i).1
    exact mul_nonneg (s.wt_nn i he) (by positivity)
  have e : total (rem u b) n ≤ total (fun i => b i^2) n + total (fun i => b i^3) n := by
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have he := Nat.le_of_lt_succ (mem_range.mp hi)
    have hn := h.nn i he
    have hp := (flag_bounds i).1
    have ht := mul_le_mul_of_nonneg_right (flag_bounds i).2 (pow_nonneg hn 3)
    have hq : 0 ≤ b i^2 + flag i * b i^3 := by positivity
    unfold rem
    linarith only [ht, mul_le_mul_of_nonneg_right (s.wt_le i) hq]
  linarith only [e, h.second, h.third, s.low]

theorem cubic_identity (u L : ℝ) (n : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i, a i = flag i * (L - b i) - 1) :
    L^3 * Q u (n+1) =
      L^2 * total (wt u) n + L * total (fun i => wt u i * b i) n +
        total (fun i => a i * window u L b i) n + total (rem u b) n := by
  unfold Q total
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [ha,window,rem]
  ring

theorem finite_transfer (s : Segment u n) (hf : ⌊u⌋₊ = n+1) (h : Differences n b)
    (hl : 1 ≤ L) (hb : b 0 = L) (ha : ∀ i ≤ n, |total a i| ≤ D)
    (hid : ∀ i, a i = flag i * (L - b i) - 1)
    (hL : L^3 ≤ 27*u) {C : ℝ} (hd : D * L^2 ≤ C*u) :
    |(2*L)^3 * P u - (2*L)^2 - 3*(2*L)| ≤ 8 * (3*C+224) := by
  have hp := s.pos
  have hn : 0 ≤ L := by linarith only [hl]
  have h₂ : L^2 ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
  have h₁ : L ≤ L^2 := by nlinarith only [hl]
  have hw := abs_le.mp (bound_window s h hl hb ha)
  have hr := bound_rem s h
  have hs := abs_le.mp (shift_bound s hf)
  have ht := abs_le.mp s.first
  have hv := abs_le.mp (h.weighted s)
  rw [hb] at hv
  have he := cubic_identity u L n a b hid
  have s₁ := mul_le_mul_of_nonneg_left hs.1 (pow_nonneg hn 3)
  have s₂ := mul_le_mul_of_nonneg_left hs.2 (pow_nonneg hn 3)
  have t₁ := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg L)
  have t₂ := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg L)
  have v₁ := mul_le_mul_of_nonneg_left hv.1 hn
  have v₂ := mul_le_mul_of_nonneg_left hv.2 hn
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he,hr.1,hw.1,s₁,t₁,v₁,h₁,h₂,hL,hd,hp]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [he,hr.2,hw.2,s₂,t₂,v₂,h₁,h₂,hL,hd]

end E1189.PrimeKernel
