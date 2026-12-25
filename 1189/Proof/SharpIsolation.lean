import SharpWeight
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

/-- The endpoint gap prevents a contained support from dropping the largest index. -/
theorem common_top (a : ℕ → ℚ) (non : ∀ j, 0 ≤ a j)
    (hi : i ∈ T) (sub : S ⊆ T) (upper : ∑ j ∈ T, a j ≤ 1)
    (lower : 1-b ≤ ∑ j ∈ S, a j) (large : b < a i) : i ∈ S := by
  by_contra miss
  have le : ∑ j ∈ insert i S, a j ≤ ∑ j ∈ T, a j :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hi sub) (fun j _ _ => non j)
  rw [sum_insert miss] at le
  linarith only [upper,lower,le,large]

theorem all_touch (common : ∀ S ∈ F, i ∈ S) : C F i = F.card := by
  rw [C,touching,filter_true_of_mem common]

theorem sum_bound (hr : 0 < R) (t : T ∈ F)
    (common : ∀ S ∈ F, i ∈ S) (sub : ∀ S ∈ F, S ⊆ T)
    (eq : d i = C F i) (rest : ∀ j ∈ T, j ≠ i → R ≤ d j) :
    ∑ S ∈ F, (R:ℚ)^(S.card-1)/volume d S ≤ 1 := by
  have id := eq.trans (all_touch common)
  have pos : 0 < d i := id.symm ▸ card_pos.mpr ⟨_,t⟩
  have aux (S : Finset ℕ) (hs : S ∈ F) :
      (R:ℚ)^(S.card-1)/volume d S ≤ 1/(d i:ℚ) := by
    have h := term_bound (D:=S.card) (b:=1) (σ:=0) hr (by norm_num)
      le_rfl (by norm_num) (by simp) le_rfl ⟨i,common S hs⟩ pos
      (fun j hj ne => by simpa using (Nat.cast_le (α:=ℚ)).mpr (rest j (sub S hs hj) ne))
    simpa only [if_pos (common S hs),one_mul] using h
  apply le_trans (sum_le_card_nsmul _ _ _ aux)
  rw [nsmul_eq_mul,← id,← mul_div_assoc,mul_one,div_self (by positivity)]

/-- Testing all nested supports simultaneously. Even one missing class is impossible. -/
theorem no_loss {δ : ℚ} (hr : 0 < R) (t : T ∈ F)
    (common : ∀ S ∈ F, i ∈ S) (sub : ∀ S ∈ F, S ⊆ T)
    (eq : d i = C F i) (rest : ∀ j ∈ T, j ≠ i → R ≤ d j)
    (error : ε * volume d T < δ)
    (grid : 1-ε ≤ (∑ S ∈ F, (R:ℚ)^(S.card-1)/volume d S) - δ/volume d T) : False := by
  have le := sum_bound hr t common sub eq rest
  have p : 0 < volume d T := by
    unfold volume
    have h : 0 < ∏ j ∈ T, d j := by
      suffices ∀ j ∈ T, d j ≠ 0 from Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr this)
      intro j hj
      apply Nat.ne_of_gt
      by_cases e : j = i
      · rw [e,eq,all_touch common]; exact card_pos.mpr ⟨_,t⟩
      exact hr.trans_le (rest j hj e)
    exact_mod_cast h
  have loss := (lt_div_iff₀ p).mpr error
  linarith only [le,grid,loss]

theorem loss_small {x : ℚ} (hx : 2 ≤ x) (size : volume d T ≤ x) :
    (1/x^5) * volume d T < 1/(4*x) := by
  have p : 0 < x := by linarith
  rw [div_mul_eq_mul_div,one_mul,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have sq : 4 ≤ x*x := by nlinarith
  have h := mul_le_mul_of_nonneg_left sq (show 0 ≤ x^3 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ 4*x by positivity),h,mul_pos (show 0 < x^2 by positivity) (show 0 < x-1 by linarith)]

#print axioms no_loss
end E1189.Sharp
