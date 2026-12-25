import Slope
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

/-- The number of points of the residual grid on a support, viewed in ℚ. -/
def volume (d : ℕ → ℕ) (S : Finset ℕ) : ℚ := ∏ j ∈ S, (d j : ℚ)

def touching (F : Finset (Finset ℕ)) (i : ℕ) := F.filter (fun S => i ∈ S)
def C (F : Finset (Finset ℕ)) (i : ℕ) := (touching F i).card

theorem volume_lower (_hσ : 0 ≤ σ) (hs : σ ≤ 1)
    (hd : ∀ j ∈ S, (1-σ)*R ≤ (d j:ℚ)) :
    (1 - S.card*σ)*(R:ℚ)^S.card ≤ volume d S := by
  induction S using Finset.induction_on with
  | empty => simp [volume]
  | @insert j S hj ih =>
    have h := hd j (mem_insert_self j S)
    have he := ih (fun i hi => hd i (mem_insert_of_mem hi))
    have hp : 0 ≤ volume d S := by
      unfold volume
      exact_mod_cast Nat.zero_le (∏ i ∈ S, d i)
    rw [card_insert_of_notMem hj,Nat.cast_succ,pow_succ]
    have id : volume d (insert j S) = volume d S * d j := by
      rw [volume,prod_insert hj,mul_comm]; rfl
    rw [id]
    have hn : 0 ≤ (1-σ) * R := mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)
    apply le_trans _ (mul_le_mul he h hn hp)
    have a : 1 - ((S.card : ℚ) + 1)*σ ≤ (1-(S.card:ℚ)*σ)*(1-σ) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) S.card) (sq_nonneg σ)]
    exact (mul_le_mul_of_nonneg_right a
      (show 0 ≤ (R:ℚ)^S.card*R by positivity)).trans (by ring_nf; exact le_rfl)

theorem volume_b (hσ : 0 ≤ σ) (hs : σ ≤ 1)
    (hb : b ≤ 1 - D*σ) (size : S.card ≤ D)
    (hd : ∀ j ∈ S, (1-σ)*R ≤ (d j:ℚ)) :
    b*(R:ℚ)^S.card ≤ volume d S := by
  apply le_trans _ (volume_lower hσ hs hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hσ) _)

theorem pivot_volume (hi : i ∈ S) : volume d S = volume d (S.erase i) * d i :=
  (prod_erase_mul _ _ hi).symm

theorem term_bound (hr : 0 < R) (bp : 0 < b) (hσ : 0 ≤ σ) (hs : σ ≤ 1)
    (hb : b ≤ 1 - D*σ) (size : S.card ≤ D) (ne : S.Nonempty) (di : 0 < d i)
    (hd : ∀ j ∈ S, j ≠ i → (1-σ)*R ≤ (d j:ℚ)) :
    b * ((R:ℚ)^(S.card-1) / volume d S) ≤
      if i ∈ S then 1/(d i:ℚ) else 1/(R:ℚ) := by
  rw [← mul_div_assoc]
  have hp : 0 < b*(R:ℚ)^(S.card-1) := by positivity
  suffices h : b*(R:ℚ)^(S.card-1) * (if i ∈ S then (d i:ℚ) else R) ≤ volume d S by
    have pos : 0 < (if i ∈ S then (d i:ℚ) else R) := by split <;> positivity
    have pv := (mul_pos hp pos).trans_le h
    have eq : b*(R:ℚ)^(S.card-1) / volume d S ≤ 1 / (if i ∈ S then (d i:ℚ) else R) :=
      (div_le_div_iff₀ pv pos).mpr (by rw [one_mul]; exact h)
    split_ifs at * <;> exact eq
  split
  · next hit =>
    rw [pivot_volume hit,← card_erase_of_mem hit]
    exact mul_le_mul_of_nonneg_right (volume_b hσ hs hb
      ((card_le_card (erase_subset _ _)).trans size)
      (fun j hj => hd j (mem_erase.mp hj).2 (mem_erase.mp hj).1)) (Nat.cast_nonneg _)
  · next miss =>
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (card_pos.mpr ne)]
    exact volume_b hσ hs hb size (fun j hj => hd j hj (fun eq => miss (eq ▸ hj)))

end E1189.Sharp
