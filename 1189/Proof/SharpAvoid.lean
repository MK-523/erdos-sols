import SharpAvoidProduct

/-!
# Extension of a prescription on the eligible large primes

Take I to be the ineligible primes and W i the free values at i.
The labels are the passing classes with nonempty ineligible support that
are still compatible with the prescription. A mark may be impossible,
as happens when a class targets a value outside a free set.
-/
noncomputable section
namespace E1189.SharpAvoid
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {I L : Type} [DecidableEq I] [Fintype I]
variable {W : I → Type} [∀ i, Fintype (W i)]

omit [Fintype I] in
theorem incidentBudget (labels : Finset L) (supp : L → Finset I) (w : L → ℚ)
    (nn : ∀ e ∈ labels, 0 ≤ w e) {D : ℕ} (pos : 0 < D)
    (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (budget : ∀ i, (∑ e ∈ labels with i ∈ supp e, w e) ≤ 1 / (4 * (D:ℚ))) :
    LocalBudget labels (touches supp) w := by
  intro e he
  have cmp : (∑ f ∈ labels with touches supp e f, w f) ≤
      ∑ i ∈ supp e, ∑ f ∈ labels with i ∈ supp f, w f := by
    simp only [sum_filter]
    rw [sum_comm (s:=supp e)]
    apply sum_le_sum
    intro f hf
    have z (i : I) (_ : i ∈ supp e) : (0:ℚ) ≤ if i ∈ supp f then w f else 0 := by
      split
      · exact nn f hf
      · exact le_rfl
    split
    · next hit =>
      obtain ⟨i,hi,hf⟩ := hit
      simpa only [if_pos hf] using single_le_sum z hi
    · exact sum_nonneg z
  have d : (0:ℚ) < D := Nat.cast_pos.mpr pos
  calc
    _ ≤ _ := cmp
    _ ≤ ∑ _i ∈ supp e, 1 / (4 * (D:ℚ)) := sum_le_sum (fun i _ => budget i)
    _ ≤ (D:ℚ) * (1 / (4 * (D:ℚ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (arity e he))
        (div_nonneg zero_le_one (mul_nonneg (by norm_num) d.le))
    _ = 1/4 := by
      rw [← mul_div_assoc,mul_comm 4]
      exact mul_div_mul_left (1:ℚ) 4 d.ne'

theorem avoid [∀ i, Nonempty (W i)] (labels : Finset L) (supp : L → Finset I)
    (mark : L → ∀ i, W i → Prop)
    (single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b)
    (hasCoord : ∀ e ∈ labels, (supp e).Nonempty)
    {D : ℕ} (pos : 0 < D) (arity : ∀ e ∈ labels, (supp e).card ≤ D)
    (budget : ∀ i, (∑ e ∈ labels with i ∈ supp e,
      ∏ j ∈ supp e, (1:ℚ) / Fintype.card (W j)) ≤ 1 / (4 * (D:ℚ))) :
    ∃ x : (i : I) → W i, ∀ e ∈ labels, ¬ (∀ i ∈ supp e, mark e i (x i)) := by
  have refl (e : L) (he : e ∈ labels) : touches supp e e := by
    obtain ⟨i,hi⟩ := hasCoord e he
    exact ⟨i,hi,hi⟩
  have nn (e : L) (_ : e ∈ labels) := chance_nn (W:=W) supp e
  exact simultaneous _ labels _ _ refl nn
    (incidentBudget labels supp (chance W supp) nn pos arity budget)
    (replacementBound labels supp mark single)

#print axioms avoid
end E1189.SharpAvoid
