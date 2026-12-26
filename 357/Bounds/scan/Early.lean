import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite summation argument to improve the error term in Triad.md.
The inequalities coming from the scans remain hypotheses. -/
open Finset
noncomputable section
namespace Triad357.Early
set_option maxHeartbeats 1200000

def c : ℝ := 106/225
theorem c_pos : 0 < c := by unfold c; norm_num

def T (n : ℝ) : ℝ := √(2*n/c)
def count (S : Finset ℕ) (p : ℕ) : ℕ := (S.filter (· ≤ p)).card
def loss (S : Finset ℕ) (t : ℝ) : ℝ := ∑ a ∈ S, max (t - a) 0

/-- The slope of the loss on the interval [p,p+1] is count S p. -/
theorem segment (S : Finset ℕ) (p : ℕ) (t : ℝ)
    (lo : p ≤ t) (hi : t ≤ p+1) :
    loss S t = loss S p + (count S p : ℝ)*(t-p) := by
  unfold loss count
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a _
  by_cases ap : a ≤ p
  · have h : (a : ℝ) ≤ p := by exact_mod_cast ap
    rw [if_pos ap, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have h : (p : ℝ)+1 ≤ a := by exact_mod_cast (show p+1 ≤ a by omega)
    rw [if_neg ap, max_eq_right (by linarith), max_eq_right (by linarith), add_zero]

/-- Exact real cutoffs avoid a rounding loss in the summation. -/
theorem accumulate (S : Finset ℕ) (F G : ℝ → ℝ) (z : G 0 = 0)
    (slope : ∀ x y, 0 ≤ x → x ≤ y → G x + F x*(y-x) ≤ G y)
    (budget : ∀ p : ℕ, (count S p : ℝ) ≤ F p) (t : ℝ) (ht : 0 ≤ t) :
    loss S t ≤ G t := by
  have step (p : ℕ) (y : ℝ) (lo : p ≤ y) (hi : y ≤ p+1) (h : loss S p ≤ G p) :
      loss S y ≤ G y := by
    rw [segment S p y lo hi]
    exact (add_le_add h (mul_le_mul_of_nonneg_right (budget p)
      (sub_nonneg.mpr lo))).trans (slope p y (by positivity) lo)
  have whole (p : ℕ) : loss S p ≤ G p := by
    induction p with
    | zero =>
        rw [Nat.cast_zero, z]
        unfold loss
        apply le_of_eq
        exact sum_eq_zero fun a _ => max_eq_right (by simp)
    | succ p ih =>
        rw [Nat.cast_succ]
        exact step p _ (by linarith) le_rfl ih
  exact step ⌊t⌋₊ t (Nat.floor_le ht) (Nat.lt_floor_add_one t).le (whole _)

private theorem sqrt_slope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 2*(y*√y-x*√x)-3*(y-x)*√x := by
  have alg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ 2*(b^2*b-a^2*a)-3*(b^2-a^2)*a := by
    linarith only [show 0 ≤ (b-a)^2*(2*b+a) by positivity]
  have h := alg (√x) (√y) (by positivity) (by positivity)
  rwa [Real.sq_sqrt hx, Real.sq_sqrt hy] at h

private theorem fourth_slope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 4*(y*√(√y)-x*√(√x))-5*(y-x)*√(√x) := by
  have alg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ 4*((b^2)^2*b-(a^2)^2*a)-5*((b^2)^2-(a^2)^2)*a := by
    linarith only [show 0 ≤ (b-a)^2*(4*b^3+3*a*b^2+2*a^2*b+a^3) by positivity]
  have h := alg (√(√x)) (√(√y)) (by positivity) (by positivity)
  rwa [Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt (Real.sqrt_nonneg y),
    Real.sq_sqrt hx, Real.sq_sqrt hy] at h

def envelope (b e d x : ℝ) := c*x + b*√x + e*√(√x) + d
def primitive (b e d x : ℝ) := c*x^2/2 + (2/3)*b*x*√x + (4/5)*e*x*√(√x) + d*x

theorem primitive_slope {b e : ℝ} (d : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    primitive b e d x + envelope b e d x*(y-x) ≤ primitive b e d y := by
  have hy := hx.trans hxy
  unfold primitive envelope
  linarith only [mul_nonneg c_pos.le (sq_nonneg (y-x)),
    mul_nonneg hb (sqrt_slope hx hy), mul_nonneg he (fourth_slope hx hy)]

theorem scale_id {n : ℝ} (hn : 0 < n) :
    0 < T n ∧ c*(T n)^2 = 2*n ∧ c*T n = √(2*c*n) := by
  have hc := c_pos
  have ht : 0 < T n := by unfold T; positivity
  have hs : c*(T n)^2 = 2*n := by
    unfold T
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨ht, hs, ?_⟩
  rw [← Real.sqrt_sq (show 0 ≤ c*T n by positivity)]
  congr 1
  linarith only [congrArg (c * ·) hs]

/-- Transform a counting estimate below the early endpoints into a bound on
the number of such endpoints, using only the sum of their terms. -/
theorem transfer (S : Finset ℕ) {n b e d : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (he : 0 ≤ e)
    (total : (∑ a ∈ S, (a:ℝ)) ≤ n)
    (budget : ∀ p : ℕ, (count S p : ℝ) ≤ envelope b e d p) :
    (S.card : ℝ) ≤ √(2*c*n) + (2/3)*b*√(T n) + (4/5)*e*√(√(T n)) + d := by
  obtain ⟨ht, hs, heq⟩ := scale_id hn
  have bound := accumulate S _ _ (by simp [primitive]) (primitive_slope d hb he)
    budget (T n) ht.le
  have ll : (∑ a ∈ S, (T n - a)) ≤ loss S (T n) :=
    sum_le_sum fun a _ => le_max_left _ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at ll
  apply le_of_mul_le_mul_right _ ht
  rw [← heq]
  unfold primitive at bound
  linarith only [bound, ll, total, hs]

/-- Inequality (4) from Triad.md for all initial segments of the fixed list A.
Only inclusion in A and the sum bound are needed for the early terms S. -/
def Scan (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) ≤ p ∧
    225 * count A p ≤ 106*p + 225*S.card + 4800

theorem triangular (S : Finset ℕ) (pos : ∀ a ∈ S, 0 < a) :
    S.card*(S.card+1) ≤ 2*(∑ a ∈ S, a) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · let b := S.max' hne
      have mem : b ∈ S := max'_mem _ _
      have large : S.card ≤ b := by
        have sub : S ⊆ Icc 1 b :=
          fun a ha => mem_Icc.mpr ⟨pos a ha, le_max' _ _ ha⟩
        have := card_le_card sub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      have step := ih (S.erase b) (erase_ssubset mem)
        (fun a ha => pos a (mem_of_mem_erase ha))
      have plus := sum_erase_add S (fun a => a) mem
      have card := card_erase_add_one mem
      rw [← card] at large ⊢
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hne]

variable {A : Finset ℕ}

private theorem scan_real (scan : Scan A) {p : ℕ} (hp : 0 < p) :
    ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, (a:ℝ)) ≤ p ∧
      (count A p : ℝ) ≤ c*p + S.card + 64/3 := by
  obtain ⟨S, sub, total, claim⟩ := scan p hp
  refine ⟨S, sub, ?_, ?_⟩
  · rw [← Nat.cast_sum]
    exact_mod_cast total
  · have h : 225 * (count A p : ℝ) ≤ 106*p + 225*S.card + 4800 := by
      exact_mod_cast claim
    unfold c
    linarith only [h]

private theorem empty_zero (pos : ∀ a ∈ A, 0 < a) : count A 0 = 0 := by
  unfold count
  rw [filter_eq_empty_iff.mpr (fun a ha => not_le.mpr (pos a ha)), card_empty]

theorem basic (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (p : ℕ) :
    (count A p : ℝ) ≤ c*p + √(2*p) + 21 := by
  by_cases hp : 0 < p
  · obtain ⟨S, sub, total, claim⟩ := scan_real scan hp
    have tri : (S.card : ℝ)*(S.card+1) ≤ 2*(∑ a ∈ S, (a : ℝ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast triangular S (fun a ha => pos a (sub ha))
    have le : (S.card : ℝ) + 1/3 ≤ √(2*p) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      by_cases h : S.card = 0
      · have one : (1:ℝ) ≤ p := by exact_mod_cast hp
        rw [h, Nat.cast_zero]
        linarith
      · have one : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
        nlinarith only [one, tri, total]
    linarith only [claim, le]
  · have := Nat.eq_zero_of_not_pos hp
    simp [this, empty_zero pos]

/-- Apply one summation step uniformly for all real coefficients. -/
theorem improve (pos : ∀ a ∈ A, 0 < a) (scan : Scan A)
    {b e d : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hd : 0 ≤ d)
    (old : ∀ p : ℕ, (count A p : ℝ) ≤ envelope b e d p) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*c*n) + (2/3)*b*√(T n)
      + (4/5)*e*√(√(T n)) + (d + 64/3) := by
  by_cases hn : 0 < n
  · obtain ⟨S, sub, total, claim⟩ := scan_real scan hn
    have budget (p : ℕ) : (count S p : ℝ) ≤ envelope b e d p := by
      have h : count S p ≤ count A p := card_le_card (filter_subset_filter _ sub)
      exact (Nat.cast_le.mpr h).trans (old p)
    have h := transfer S (by exact_mod_cast hn) hb he total budget
    linarith only [h, claim]
  · have := Nat.eq_zero_of_not_pos hn
    rw [this, empty_zero pos, Nat.cast_zero, mul_zero]
    positivity

theorem first (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*c*n) + (2/3)*√(2*T n) + 127/3 := by
  have old (p : ℕ) : (count A p : ℝ) ≤ envelope (√2) 0 21 p := by
    simpa [envelope, Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)] using basic pos scan p
  have h := improve pos scan (by positivity) (by norm_num) (by norm_num) old n
  rw [Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [h]

private theorem scale_sqrt (x : ℝ) :
    √(2*T x) = √2 * √(√(2/c)) * √(√x) := by
  have hc := c_pos
  unfold T
  rw [show 2*x/c = 2/c*x by ring, Real.sqrt_mul (by positivity : 0 ≤ 2/c),
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by positivity : 0 ≤ √(2/c)), mul_assoc]

theorem second (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*c*n) + (2/3)*√(2*c*T n)
      + (8/15)*√(2*T (T n)) + 191/3 := by
  have hc := c_pos
  have old (p : ℕ) :
      (count A p : ℝ) ≤ envelope (√(2*c)) ((2/3)*√2*√(√(2/c))) (127/3) p := by
    have h := first pos scan p
    rw [scale_sqrt, Real.sqrt_mul (by positivity : 0 ≤ 2*c)] at h
    unfold envelope
    linarith only [h]
  have h := improve pos scan (by positivity) (by positivity) (by norm_num) old n
  rw [scale_sqrt, Real.sqrt_mul (by positivity : 0 ≤ 2*c) (T n)]
  linarith only [h]

end Triad357.Early

#print axioms Triad357.Early.accumulate
#print axioms Triad357.Early.transfer
#print axioms Triad357.Early.triangular
#print axioms Triad357.Early.basic
#print axioms Triad357.Early.first
#print axioms Triad357.Early.second
