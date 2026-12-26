import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sampling an arbitrary subset of a finite residue ring with two seeds

For independent uniform seeds x,y the values x+i*y are pairwise independent
when differences of distinct indices are units.
We compute the exact second central moment, including seeds with y=0.
-/

noncomputable section
namespace E1189.PairSampling
open Finset
variable {p : ℕ} [NeZero p]

/-- Number of successful tests using the affine progression indexed by T. -/
def hits (T A : Finset (ZMod p)) (s : ZMod p × ZMod p) : ℕ :=
  (T.filter fun i => s.1 + i * s.2 ∈ A).card

/-- Seeds whose estimate is off by more than the given relative tolerance. -/
def bad (T A : Finset (ZMod p)) (ε : ℝ) : Finset (ZMod p × ZMod p) :=
  univ.filter fun s =>
    |(hits T A s : ℝ) * p - (T.card : ℝ) * A.card| > ε * ((T.card : ℝ) * A.card)

/-- For indices with invertible difference, two values recover both seeds. -/
def pairEquiv (i j : ZMod p) (h : IsUnit (i - j)) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
  Equiv.ofBijective (fun s => (s.1 + i * s.2, s.1 + j * s.2)) (by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    obtain ⟨hi, hj⟩ := Prod.mk.inj he
    have hy : y = v := by
      apply h.mul_left_cancel
      calc
        (i - j) * y = (x + i * y) - (x + j * y) := by ring
        _ = (u + i * v) - (u + j * v) := by rw [hi,hj]
        _ = (i - j) * v := by ring
    subst v
    exact Prod.ext (add_right_cancel hi) rfl)

private def center (A : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  (if z ∈ A then (p : ℝ) else 0) - (A.card : ℝ)

private theorem center_sum (A : Finset (ZMod p)) : ∑ z, center A z = 0 := by
  simp only [center, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    card_univ, ZMod.card]
  simp [mul_comm]

private theorem center_sq (A : Finset (ZMod p)) :
    ∑ z, center A z ^ 2 = (p : ℝ) * A.card * ((p : ℝ) - A.card) := by
  have he (z : ZMod p) : center A z ^ 2 =
      (if z ∈ A then (p : ℝ)^2 - 2 * p * A.card else 0) + (A.card : ℝ)^2 := by
    unfold center
    split <;> ring
  simp only [he, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_univ,
    ZMod.card, filter_mem_eq_inter, univ_inter]
  ring

private theorem cross (A : Finset (ZMod p)) (i j : ZMod p) (h : IsUnit (i - j)) :
    ∑ s : ZMod p × ZMod p, center A (s.1 + i * s.2) * center A (s.1 + j * s.2) = 0 := by
  calc
    _ = ∑ t : ZMod p × ZMod p, center A t.1 * center A t.2 :=
      (pairEquiv i j h).sum_comp (fun t => center A t.1 * center A t.2)
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum, center_sum]

private theorem diagonal (A : Finset (ZMod p)) (i : ZMod p) :
    ∑ s : ZMod p × ZMod p, center A (s.1 + i * s.2) * center A (s.1 + i * s.2) =
      (p : ℝ)^2 * A.card * ((p : ℝ) - A.card) := by
  rw [Fintype.sum_prod_type_right]
  calc
    _ = ∑ _ : ZMod p, ∑ z, center A z ^ 2 := by
      refine sum_congr rfl ?_
      intro y _
      simp only [← sq]
      exact Equiv.sum_comp (Equiv.addRight (i * y)) (fun z => center A z ^ 2)
    _ = _ := by
      rw [center_sq, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring

omit [NeZero p] in
private theorem center_hits (T A : Finset (ZMod p)) (s : ZMod p × ZMod p) :
    (hits T A s : ℝ) * p - (T.card : ℝ) * A.card =
      ∑ i ∈ T, center A (s.1 + i * s.2) := by
  simp only [center, hits, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]

/-- Exact second central moment before dividing by the number of seeds. -/
theorem variance (T A : Finset (ZMod p))
    (hTunit : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsUnit (i - j)) :
    ∑ s : ZMod p × ZMod p, ((hits T A s : ℝ) * p - (T.card : ℝ) * A.card) ^ 2 =
      (T.card : ℝ) * ((p : ℝ)^2 * A.card * ((p : ℝ) - A.card)) := by
  simp only [center_hits, pow_two, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ T, (p : ℝ)^2 * A.card * ((p : ℝ) - A.card) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [sum_comm, sum_eq_single_of_mem i hi, diagonal]
      intro j hjmem hj
      exact cross A i j (hTunit i hi j hjmem hj.symm)
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_two]

/-- A relative Chebyshev inequality for affine sampling. -/
theorem bad_bound {T A : Finset (ZMod p)} {ε : ℝ}
    (hT : T.Nonempty) (hA : A.Nonempty) (hε : 0 < ε)
    (hTunit : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsUnit (i - j)) :
    ((bad T A ε).card : ℝ) * ((T.card : ℝ) * A.card) * ε^2 ≤ (p : ℝ)^3 := by
  have htc : 0 < T.card := card_pos.mpr hT
  have hac : 0 < A.card := card_pos.mpr hA
  have hc : 0 < (T.card : ℝ) * A.card := by positivity
  apply le_of_mul_le_mul_right _ hc
  calc
    _ = ∑ _ ∈ bad T A ε, (ε * ((T.card : ℝ) * A.card))^2 := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ s ∈ bad T A ε, ((hits T A s : ℝ) * p - (T.card : ℝ) * A.card)^2 := by
      refine sum_le_sum ?_
      intro s hs
      rw [sq_le_sq, abs_of_pos (mul_pos hε hc)]
      exact (mem_filter.mp hs).2.le
    _ ≤ ∑ s : ZMod p × ZMod p, ((hits T A s : ℝ) * p - (T.card : ℝ) * A.card)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = _ := variance T A hTunit
    _ ≤ (T.card : ℝ) * ((p : ℝ)^2 * A.card * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
        (by positivity)
    _ = _ := by ring

#print axioms variance
#print axioms bad_bound
end E1189.PairSampling
