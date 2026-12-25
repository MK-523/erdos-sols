import SharpGrid
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

/-- F consists of the allowed supports contained in a fixed active gate set T. -/
def CoversGrid (F : Finset (Finset ℕ)) (R : ℕ) (ε : ℚ) (d : ℕ → ℕ) :=
  1 - ε ≤ ∑ S ∈ F, ((R:ℚ)^(S.card-1) / volume d S)

structure Settings (M R D : ℕ) (σ b ε : ℚ) : Prop where
  hr : 0 < R
  bp : 0 < b
  hσ : 0 ≤ σ
  hs : σ < 1
  hb : b ≤ 1 - D*σ
  gap : (M:ℚ)/(M+1) + (M:ℚ)/R < b*(1-ε)

theorem ratio_le {n d : ℕ} (h : n < d) (hM : n ≤ M) :
    (n:ℚ) / d ≤ (M:ℚ)/(M+1) := by
  have pos : 0 < (d:ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hd : (n:ℚ)+1 ≤ d := by exact_mod_cast h
  have le : (n:ℚ) ≤ M := by exact_mod_cast hM
  rw [div_le_div_iff₀ pos (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) M),le]

theorem pivot_count (cfg : Settings M R D σ b ε)
    (count : F.card ≤ M) (shape : ∀ S ∈ F, S.Nonempty ∧ S.card ≤ D ∧ S ⊆ T)
    (full : (∀ j ∈ T, 0 < d j) → CoversGrid F R ε d)
    (other : ∀ j ∈ T, j ≠ i → (1-σ)*R ≤ (d j:ℚ)) :
    d i ≤ C F i := by
  by_contra! gt
  have pos : 0 < d i := Nat.zero_lt_of_lt gt
  let cost := fun S : Finset ℕ => if i ∈ S then 1/(d i:ℚ) else 1/(R:ℚ)
  have hi : b*(1-ε) ≤ ∑ S ∈ F, cost S := by
    have good (j : ℕ) (hj : j ∈ T) : 0 < d j := by
      by_cases e : j = i
      · exact e.symm ▸ pos
      have hp := (mul_pos (sub_pos.mpr cfg.hs) (Nat.cast_pos.mpr cfg.hr)).trans_le (other j hj e)
      exact Nat.cast_pos.mp hp
    apply le_trans (mul_le_mul_of_nonneg_left (full good) cfg.bp.le)
    rw [mul_sum]
    apply sum_le_sum
    intro S hs
    obtain ⟨ne,sz,sub⟩ := shape S hs
    exact term_bound cfg.hr cfg.bp cfg.hσ cfg.hs.le cfg.hb sz ne pos
      (fun j hj => other j (sub hj))
  have top : ∑ S ∈ F, cost S ≤ (M:ℚ)/(M+1)+(M:ℚ)/R := by
    rw [← sum_filter_add_sum_filter_not F (fun S => i ∈ S)]
    apply add_le_add
    · have num := ratio_le gt (show C F i ≤ M from (card_filter_le _ _).trans count)
      apply le_trans _ num
      unfold C touching
      simpa only [nsmul_eq_mul,← mul_div_assoc,mul_one] using
        (sum_le_card_nsmul (F.filter fun S => i ∈ S) cost (1/(d i:ℚ))
          (fun S hs => by simp only [cost,if_pos (mem_filter.mp hs).2,le_refl]))
    · have h := sum_le_card_nsmul (F.filter fun S => i ∉ S) cost (1/(R:ℚ))
          (fun S hs => by simp only [cost,if_neg (mem_filter.mp hs).2,le_refl])
      rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at h
      exact h.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((card_filter_le _ _).trans count)) (Nat.cast_nonneg _))
  exact cfg.gap.not_ge (hi.trans top)

#print axioms pivot_count
end E1189.Sharp
