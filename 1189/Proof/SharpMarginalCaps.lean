import SharpMarginalFubini
/-! # Conditional atom budget per medium group -/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
open SharpMoment SharpMoment.Test
set_option maxHeartbeats 2300000
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable (A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))

def cost (s : Slots A) (z : Sigma Q) : ℚ :=
  (if (A z.1).eligible (s z.1).val z.2 then 1 else 0) +
    1/4 * (1 / (Fintype.card (Q z.1) : ℚ))

omit [Fintype J] [DecidableEq J] [∀ z, Fintype (W z)] in
theorem cost_nn (s : Slots A) (z : Sigma Q) : 0 ≤ cost A s z := by
  unfold cost
  refine add_nonneg ?_ (mul_nonneg (by norm_num) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  split <;> norm_num

omit [Fintype J] [DecidableEq J] in
theorem cost_cap (s : Slots A) (z : Sigma Q) (v : W z) :
    freq A s z v ≤ cost A s z := by
  rcases z with ⟨j,q⟩
  by_cases e : (A j).eligible (s j).val q
  · have le : ((A j).choice q).prob (s j) v ≤ 1 := by
      rw [← ((A j).choice q).prob_sum (s j)]
      exact single_le_sum (f:=((A j).choice q).prob (s j))
        (fun u _ => ((A j).choice q).prob_nn _ u) (mem_univ v)
    apply le.trans
    simp only [cost,if_pos e]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  · simp only [cost,if_neg e,zero_add]
    exact ((A j).choice q).off_cap (s j) e v

omit [Fintype J] [DecidableEq J] [∀ z, Fintype (W z)] in
theorem group_sum (s : Slots A) (j : J) : (∑ q : Q j, cost A s ⟨j,q⟩) ≤ 5/4 := by
  have one : (univ.filter fun q => (A j).eligible (s j).val q).card ≤ 1 := by
    rw [card_le_one]
    intro q hq v hv
    exact (A j).one_prime (s j) (mem_filter.mp hq).2 (mem_filter.mp hv).2
  have h : 0 < (Fintype.card (Q j) : ℚ) := Nat.cast_pos.mpr (A j).pos
  have cast := Nat.cast_le (α:=ℚ) |>.mpr one
  rw [Nat.cast_one] at cast
  change (∑ q : Q j, ((if (A j).eligible (s j).val q then (1:ℚ) else 0) + 1/4 * (1/(Fintype.card (Q j):ℚ)))) ≤ 5/4
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,card_univ]
  rw [mul_left_comm _ (1/4:ℚ),mul_one_div_cancel h.ne']
  linarith

omit [DecidableEq J] [∀ z, Fintype (W z)] in
theorem cost_sum (s : Slots A) :
    (∑ z, cost A s z) ≤ (Fintype.card J : ℚ) * (5/4) := by
  rw [Fintype.sum_sigma]
  simpa using (sum_le_card_nsmul univ _ _ (fun j _ => group_sum A s j))

#print axioms cost_sum
end E1189.SharpMarginal
