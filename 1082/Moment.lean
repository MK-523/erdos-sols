import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local moment estimates for Erdős #1082. The scalar type is any linearly
ordered field, in particular the real numbers. Distances and their
geometric identities are not formalized here.
-/

namespace Erdos1082

open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ι : Type*}

/-- Integrality of the degree yields the piecewise-linear penalty. -/
theorem degree_gap (a : ℕ) : |(a : R) - 3| ≤ ((a : R) - 3)^2 := by
  rcases lt_trichotomy a 3 with ha | ha | ha
  · have h : (a : R) ≤ 2 := by exact_mod_cast (show a ≤ 2 by omega)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · subst a
    norm_num
  · have h : (4 : R) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- One distance label. The raw sums give the empirical first and second
moments of centered radii r and degrees a, with normalization N.
The conclusion includes both branches of the maximum M in Integer.md. -/
theorem integer_max_penalty (S : Finset ι) (a : ι → ℕ) (r : ι → R)
    (N m p t W : R)
    (hn : N = (S.card : R)) (hN : 0 < N)
    (hm : ∑ i ∈ S, (a i : R) = N*m)
    (hr : ∑ i ∈ S, r i = 0)
    (ht : ∑ i ∈ S, (r i)^2 = N*t)
    (hp : ∑ i ∈ S, (a i : R)*r i = N*(m*p))
    (hw : ∑ i ∈ S, ((a i : R)-3)^2 = N*W) :
    max (m^2*p^2+t*(m-3)^2) (t*|m-3|) ≤ t*W := by
  have hsum (x : R) : (∑ _i ∈ S, x) = N*x := by
    rw [hn, sum_const, nsmul_eq_mul]
  have hpos : 0 ≤ t := by
    apply nonneg_of_mul_nonneg_right _ hN
    rw [← ht]
    exact sum_nonneg fun i _ => sq_nonneg (r i)
  have hh : (∑ i ∈ S, ((a i : R) - m) * r i) = N*(m*p) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hr, hp, mul_zero, sub_zero]
  have hvar : (∑ i ∈ S, ((a i : R) - m)^2) = N*(W-(m-3)^2) := by
    calc
      _ = ∑ i ∈ S, (((a i : R) - 3)^2 -
          (2*m-6)*(a i : R) + (m^2-9)) := by
            apply sum_congr rfl
            intro i _
            ring
      _ = _ := by
            rw [sum_add_distrib, sum_sub_distrib, hw, ← mul_sum, hm, hsum]
            ring
  apply max_le
  · have h := sum_mul_sq_le_sq_mul_sq S (fun i => (a i : R)-m) r
    rw [hh, hvar, ht] at h
    apply le_of_mul_le_mul_left _ (mul_pos hN hN)
    nlinarith only [h]
  · apply mul_le_mul_of_nonneg_left _ hpos
    apply le_of_mul_le_mul_left _ hN
    have h := abs_sum_le_sum_abs (fun i => (a i : R)-3) S
    have h' : (∑ i ∈ S, |(a i : R)-3|) ≤ N*W := by
      rw [← hw]
      exact sum_le_sum fun i _ => degree_gap (a i)
    rw [sum_sub_distrib, hm, hsum, ← mul_sub, abs_mul, abs_of_pos hN] at h
    exact h.trans h'

/-- Shifted positive-part penalty. The label weights need not sum to one.
Here h is the unshifted lower bound, w is the averaged product of
centered radii, and l is the distance parameter lambda. -/
theorem shifted_penalty (S : Finset ι) (b h w l : ι → R) (s t : R)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hs : 0 ≤ s)
    (hh : ∀ i ∈ S, h i ≤ w i)
    (hw : ∑ i ∈ S, b i * (w i)^2 ≤ t^2)
    (hc : ∑ i ∈ S, b i * (w i * l i) ≤ 0)
    (hl : ∑ i ∈ S, b i * (l i)^2 ≤ 2*(2+t)) :
    (∑ i ∈ S, b i * (max (h i + s*l i) 0)^2) ≤
      t^2 + 2*s^2*(2+t) := by
  calc
    _ ≤ ∑ i ∈ S, b i * (w i + s*l i)^2 := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hb i hi)
      rcases le_total (h i + s*l i) 0 with hneg | hpos
      · rw [max_eq_right hneg, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left hpos]
        exact pow_le_pow_left₀ hpos (add_le_add_left (hh i hi) _) 2
    _ = ∑ i ∈ S, (b i*(w i)^2 + (2*s)*(b i*(w i*l i)) +
         s^2*(b i*(l i)^2)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*s by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hl (sq_nonneg s)
      nlinarith only [hw, h₁, h₂]


/-- The required nonpositive cross term on all ordered pairs, including
the diagonal, with l(i,j) = r i + r j - 2*(x i*x j + y i*y j). -/
theorem shift_cross_nonpos (S : Finset ι) (r x y : ι → R)
    (hr : ∑ i ∈ S, r i = 0) :
    (∑ i ∈ S, ∑ j ∈ S, r i*r j*
      (r i + r j - 2*(x i*x j + y i*y j))) ≤ 0 := by
  calc
    _ = (∑ i ∈ S, (r i)^2)*(∑ i ∈ S, r i) +
        (∑ i ∈ S, r i)*(∑ i ∈ S, (r i)^2) -
        2*((∑ i ∈ S, r i*x i)^2 + (∑ i ∈ S, r i*y i)^2) := by
      simp only [pow_two, mul_add, mul_sum, sum_mul, ← sum_add_distrib,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ 0 := by
      rw [hr, mul_zero, zero_mul]
      nlinarith only [sq_nonneg (∑ i ∈ S, r i*x i), sq_nonneg (∑ i ∈ S, r i*y i)]

#print axioms shift_cross_nonpos
#print axioms integer_max_penalty
#print axioms shifted_penalty

end Erdos1082

