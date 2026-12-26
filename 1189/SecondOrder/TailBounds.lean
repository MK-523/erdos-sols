import TailAlgebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Supremum definitions of the two absolutely convergent series. The
estimates below give an explicit error after any positive number of terms. -/
noncomputable section
namespace E1189.Second
open Finset
set_option maxHeartbeats 1300000

theorem sum_div (A : Finset ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ A, f i)/x = ∑ i ∈ A, f i/x := by
  simp only [div_eq_mul_inv,sum_mul]

def total (f : ℕ → ℝ) : ℝ := ⨆ n : ℕ, ∑ j ∈ range n, f j

variable {u f : ℕ → ℝ} {B : ℝ}

theorem partial_bounds (hb : 0 ≤ B) (hu : ∀ j, 1 ≤ u j)
    (hn : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ B*(1/u j-1/u (j+1))) (n : ℕ) :
    (∑ j ∈ range n, f j) ≤ total f ∧
    total f ≤ (∑ j ∈ range n, f j) + B/u n := by
  have h : ∀ m, ∑ j ∈ range m, f j ≤ (∑ j ∈ range n, f j) + B/u n := by
    intro m
    rcases le_total n m with e|e
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [sum_range_add]
      exact add_le_add le_rfl (sum_tail f u hb hu hf n k)
    · apply le_add_of_le_of_nonneg
      · exact sum_le_sum_of_subset_of_nonneg (range_mono e) fun j _ _ => hn j
      · exact div_nonneg hb (zero_le_one.trans (hu n))
  exact ⟨le_ciSup (show BddAbove (Set.range fun m => ∑ j ∈ range m, f j) from ⟨_,by rintro _ ⟨m,rfl⟩; exact h m⟩) n,ciSup_le h⟩

def tau (g : ℕ → ℝ) : ℝ := total fun j => g j ^ 2

def beta (g l : ℕ → ℝ) : ℝ := -(total fun j => g j ^ 2 * (-l j))

def moment (g l : ℕ → ℝ) (j : ℕ) := g j ^ 2 * (1+|l j|^3)

structure Gains (g l u : ℕ → ℝ) (B : ℝ) : Prop where
  pos : ∀ j, 0 < g j
  sign : ∀ j, l j ≤ 0
  one : ∀ j, 1 ≤ u j
  nn : 0 ≤ B
  majorant : ∀ j, moment g l j ≤ B*(1/u j-1/u (j+1))

variable {g l : ℕ → ℝ}

theorem Gains.sq_le (h : Gains g l u B) (j : ℕ) :
    g j ^ 2 ≤ B*(1/u j-1/u (j+1)) := by
  refine le_trans ?_ (h.majorant j)
  unfold moment
  linarith only [mul_nonneg (sq_nonneg (g j)) (pow_nonneg (abs_nonneg (l j)) 3)]

theorem Gains.log_le (h : Gains g l u B) (j : ℕ) :
    g j ^ 2 * (-l j) ≤ B*(1/u j-1/u (j+1)) := by
  refine le_trans ?_ (h.majorant j)
  exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (linear_moment (abs_nonneg _))) (sq_nonneg _)

theorem Gains.tau_pos (h : Gains g l u B) : 0 < tau g := by
  have a := (partial_bounds h.nn h.one (fun j => sq_nonneg (g j)) h.sq_le 1).1
  rw [sum_range_one] at a
  exact lt_of_lt_of_le (sq_pos_of_pos (h.pos 0)) a

theorem Gains.tau_error (h : Gains g l u B) (n : ℕ) :
    |(∑ j ∈ range n, g j ^ 2) - tau g| ≤ B/u n := by
  obtain ⟨a,b⟩ := partial_bounds h.nn h.one (fun j => sq_nonneg (g j)) h.sq_le n
  unfold tau
  rw [abs_of_nonpos (sub_nonpos.mpr a)]
  linarith

theorem Gains.beta_error (h : Gains g l u B) (n : ℕ) :
    |(∑ j ∈ range n, g j ^ 2*l j) - beta g l| ≤ B/u n := by
  have d := partial_bounds h.nn h.one
    (fun j => mul_nonneg (sq_nonneg (g j)) (neg_nonneg.mpr (h.sign j))) h.log_le n
  simp only [mul_neg, sum_neg_distrib] at d
  unfold beta
  have q := d.1
  have w := d.2
  simp only [mul_neg]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Gains.cubic (h : Gains g l u B) (n : ℕ) :
    (∑ j ∈ range n, g j ^ 2 / tau g * (1+|l j|^3)) ≤ (B/u 0)/tau g := by
  have d := sum_tail (moment g l) u h.nn h.one h.majorant 0 n
  simp only [Nat.zero_add, moment] at d
  simp_rw [div_mul_eq_mul_div,← sum_div]
  exact div_le_div_of_nonneg_right d h.tau_pos.le

def tailConstant (g l : ℕ → ℝ) (B : ℝ) : ℝ :=
  (1+|beta g l / tau g|)*B/tau g

theorem Gains.shifted (h : Gains g l u B) (n : ℕ) :
    |(∑ j ∈ range n, g j ^ 2 / tau g * (l j - beta g l/tau g))| ≤
      tailConstant g l B/u n := by
  let t := beta g l / tau g
  have hp := h.tau_pos
  have ht : t*tau g = beta g l := div_mul_cancel₀ _ hp.ne'
  have e : (∑ j ∈ range n, g j ^ 2 / tau g * (l j - beta g l/tau g)) =
      ((∑ j ∈ range n, g j ^ 2*l j) - beta g l -
      t*((∑ j ∈ range n, g j ^ 2) - tau g))/tau g := by
    simp_rw [div_mul_eq_mul_div,mul_sub,← sum_div,sum_sub_distrib,← sum_mul]
    congr 1
    change _ - _ * t = _
    linarith only [ht]
  rw [e,abs_div,abs_of_pos hp]
  have q := h.beta_error n
  have r := mul_le_mul_of_nonneg_left (h.tau_error n) (abs_nonneg t)
  rw [← abs_mul] at r
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add q r)) hp.le).trans
  unfold tailConstant t
  exact le_of_eq (by ring)

end E1189.Second
