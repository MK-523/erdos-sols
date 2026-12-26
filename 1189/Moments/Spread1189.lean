import Structure1189

/-!
# Eliminating individual support tests

On integers between 0 and B the product of (1 - x/j) for j = 1,...,B
is the indicator of zero. Under a sum over k-element sets, multiplication
by a separable term can instead be applied to the individual row weights.
This moves the entire zero-detection polynomial outside the subset sum.
-/
noncomputable section
namespace E1189.Moments
open Finset

def zeroPoly : ℕ → ℚ → ℚ
  | 0, _ => 1
  | r+1, x => (1 - x / ((r:ℚ)+1)) * zeroPoly r x

theorem zeroPoly_zero (r : ℕ) : zeroPoly r 0 = 1 := by
  induction r <;> simp_all [zeroPoly]

theorem zeroPoly_pos {r m : ℕ} (hm : 0 < m) (h : m ≤ r) :
    zeroPoly r (m:ℚ) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [zeroPoly]
    by_cases h' : m ≤ r
    · rw [ih h',mul_zero]
    have he : m = r+1 := by omega
    rw [he,Nat.cast_add,Nat.cast_one,div_self (by positivity),sub_self,zero_mul]

variable {α : Type} (A : Finset α) (c : α → ℚ) (f : α → ℕ → ℚ)

def capacity (S : Finset ℕ) : ℚ :=
  ∑ a ∈ A, c a * ∏ d ∈ S, f a d

/-- The input functional will be a single elementary symmetric coefficient.
Each step only multiplies individual row weights by specified factors. -/
def spread (E : (ℕ → ℚ) → ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, w => E w
  | r+1, w => spread E r w -
      (∑ a ∈ A, c a * spread E r (fun d => w d * f a d)) / ((r:ℚ)+1)

theorem spread_eq (E : (ℕ → ℚ) → ℚ) (V : Finset ℕ) (k : ℕ)
    (he : ∀ w, E w = ∑ S ∈ V.powersetCard k, ∏ d ∈ S, w d)
    (r : ℕ) (w : ℕ → ℚ) :
    spread A c f E r w =
      ∑ S ∈ V.powersetCard k, (∏ d ∈ S, w d) * zeroPoly r (capacity A c f S) := by
  induction r generalizing w with
  | zero => simpa only [spread, zeroPoly, mul_one] using he w
  | succ r ih =>
    rw [spread,ih]
    simp_rw [ih,Finset.mul_sum]
    rw [sum_comm (s := A),div_eq_mul_inv,Finset.sum_mul,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro S _
    simp_rw [prod_mul_distrib]
    rw [← div_eq_mul_inv,zeroPoly]
    have eq : (∑ a ∈ A, c a * (((∏ d ∈ S, w d) * ∏ d ∈ S, f a d) *
          zeroPoly r (capacity A c f S))) =
        (∏ d ∈ S, w d) * zeroPoly r (capacity A c f S) * capacity A c f S := by
      conv_rhs => rhs; unfold capacity
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    ring

#print axioms spread_eq

end E1189.Moments
