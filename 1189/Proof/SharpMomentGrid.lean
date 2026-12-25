import SharpMomentCylinder

/-! # Averaging the conditional grid test

The exceptional probability is charged once.  All the remaining inequalities
allow dependence between the numbers of hits on different supports.
-/
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {R : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {Ω L : Type} [Fintype Ω]

variable {ε δ : ℚ} {U : Finset ℕ}

theorem grid_expect (p : Ω → ℚ) (X : Ω → Finset ℕ → ℚ)
    (good : Finset Ω) (hp : ∀ w, 0 ≤ p w) (hx : ∀ w, ∀ S ∈ F, 0 ≤ X w S)
    (hg : 1 - ε ≤ ∑ w ∈ good, p w)
    (grid : ∀ w ∈ good, 1 ≤ ∑ S ∈ F, X w S / volume d S) :
    1 - ε ≤ ∑ S ∈ F, (∑ w, p w * X w S) / volume d S := by
  have pos (w : Ω) (S : Finset ℕ) (hs : S ∈ F) : 0 ≤ p w * (X w S / volume d S) :=
    mul_nonneg (hp w) (div_nonneg (hx w S hs) (prod_nonneg fun _ _ => Nat.cast_nonneg _))
  calc
    _ ≤ ∑ w ∈ good, p w := hg
    _ ≤ ∑ w ∈ good, p w * ∑ S ∈ F, X w S / volume d S :=
      sum_le_sum fun w hw => le_mul_of_one_le_right (hp w) (grid w hw)
    _ = ∑ w ∈ good, ∑ S ∈ F, p w * (X w S / volume d S) := by simp only [mul_sum]
    _ ≤ ∑ w, ∑ S ∈ F, p w * (X w S / volume d S) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => sum_nonneg (pos w)
    _ = _ := by rw [sum_comm]; simp only [div_eq_mul_inv,sum_mul,mul_assoc]

theorem grid_average (p : Ω → ℚ) (X : Ω → Finset ℕ → ℚ)
    (good : Finset Ω) (hp : ∀ w, 0 ≤ p w) (hx : ∀ w, ∀ S ∈ F, 0 ≤ X w S)
    (hg : 1 - ε ≤ ∑ w ∈ good, p w)
    (grid : ∀ w ∈ good, 1 ≤ ∑ S ∈ F, X w S / volume d S)
    (budget : ∀ S ∈ F, (∑ w, p w * X w S) ≤ (R:ℚ)^(S.card-1)) :
    1 - ε ≤ ∑ S ∈ F, (R:ℚ)^(S.card-1) / volume d S :=
  (grid_expect p X good hp hx hg grid).trans (sum_le_sum fun S hs =>
    div_le_div_of_nonneg_right (budget S hs) (prod_nonneg fun _ _ => Nat.cast_nonneg _))

theorem grid_average_loss (p : Ω → ℚ) (X : Ω → Finset ℕ → ℚ)
    (good : Finset Ω) (hp : ∀ w, 0 ≤ p w) (hx : ∀ w, ∀ S ∈ F, 0 ≤ X w S)
    (hg : 1 - ε ≤ ∑ w ∈ good, p w)
    (grid : ∀ w ∈ good, 1 ≤ ∑ S ∈ F, X w S / volume d S)
    (budget : ∀ S ∈ F, (∑ w, p w * X w S) ≤ (R:ℚ)^(S.card-1))
    (hu : U ∈ F) (loss : (∑ w, p w * X w U) + δ ≤ (R:ℚ)^(U.card-1)) :
    1 - ε + δ / volume d U ≤ ∑ S ∈ F, (R:ℚ)^(S.card-1) / volume d S := by
  apply le_trans (add_le_add_left (grid_expect p X good hp hx hg grid) _)
  rw [← sum_erase_add F _ hu,← sum_erase_add F (fun S => (R:ℚ)^(S.card-1) / volume d S) hu,
    add_assoc,← add_div]
  refine add_le_add (sum_le_sum fun S hs => ?_) ?_
  · exact div_le_div_of_nonneg_right (budget S (mem_erase.mp hs).2)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right loss (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem covered_average (p : Ω → ℚ) (labels : Ω → Finset ℕ → Finset L)
    (t : Ω → Finset ℕ → L → ℕ → ℕ)
    (good : Finset Ω) (hp : ∀ w, 0 ≤ p w)
    (hg : 1 - ε ≤ ∑ w ∈ good, p w) (hs : ∀ S ∈ F, S ⊆ T)
    (ht : ∀ j ∈ T, 0 < d j) (hc : ∀ w ∈ good, GridCovered T d F (labels w) (t w))
    (budget : ∀ S ∈ F, (∑ w, p w * ((labels w S).card:ℚ)) ≤ (R:ℚ)^(S.card-1)) :
    1 - ε ≤ ∑ S ∈ F, (R:ℚ)^(S.card-1) / volume d S :=
  grid_average p (fun w S => (labels w S).card) good hp (fun _ _ _ => Nat.cast_nonneg _)
    hg (fun w hw => grid_inequality (labels w) (t w) hs ht (hc w hw)) budget

#print axioms grid_average
#print axioms grid_average_loss
#print axioms covered_average
end E1189.Sharp
