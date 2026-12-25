import PrimeBands
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 2100
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem Huge.power (h : Huge w) : Huge (w^10) :=
  ⟨h.big.trans (Nat.le_self_pow (by decide) _),h.enough.trans (Nat.le_self_pow (by decide) _)⟩

abbrev Aux := Fin 2 ⊕ (Fin 2 × Fin 20) ⊕ Unit

structure Choice (u : ℕ) where
  f : Aux ↪ ℕ
  prime : ∀ j, Nat.Prime (f j)
  large : ∀ j, 1000 ≤ f j
  small : ∀ j, f j ≤ u^5
  prod : ∀ i : Fin 2, u^84 ≤ (∏ j : Fin 20, f (.inr (.inl (i,j)))) ∧
    (∏ j : Fin 20, f (.inr (.inl (i,j)))) ≤ u^86

theorem aux_card : Fintype.card Aux = 43 := by
  simp [Aux,Fintype.card_sum,Fintype.card_prod]

theorem choices (h : Huge w) : Nonempty (Choice (w^10)) := by
  have count : Fintype.card Aux ≤ Fintype.card (band w 42) := by
    rw [aux_card,Fintype.card_coe]
    have t := band_card h (by decide : 1 ≤ 42) (by decide)
    have ha := Bigger h (show 0 < 42 by decide)
    rw [pow_zero] at ha
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le count
  let f := g.trans (Function.Embedding.subtype (· ∈ band w 42))
  have mem (j : Aux) : f j ∈ band w 42 := (g j).property
  refine ⟨f,fun j => (mem_band.mp (mem j)).1,?_,?_,?_⟩
  · intro j
    exact (le_trans (by decide : 1000 ≤ 10^12) h.big).trans
      ((Nat.le_self_pow (by decide : 42 ≠ 0) _).trans (mem_band.mp (mem j)).2.1.le)
  · intro j
    rw [← pow_mul]
    exact (mem_band.mp (mem j)).2.2.trans (Nat.pow_le_pow_right h.pos (by decide))
  · intro i
    constructor
    · calc
        _ = ∏ _ : Fin 20, w^42 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul]
        _ ≤ _ := prod_le_prod' (fun j _ => (mem_band.mp (mem (.inr (.inl (i,j))))).2.1.le)
    · calc
        _ ≤ ∏ _ : Fin 20, w^43 := prod_le_prod' (fun j _ =>
          (mem_band.mp (mem (.inr (.inl (i,j))))).2.2)
        _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul]

def boundC := 360000 * 2^2000
def start (z : ℕ) := (z^10)^200

theorem scales (hz : Huge w) (hk : start w ≤ k) :
    ∃ u, Huge u ∧ Nonempty (Choice u) ∧ u^180 ≤ k ∧ 360000*k ≤ u^200 ∧
      u^200 ≤ boundC*k := by
  have poss : ∃ z, 360000*k ≤ start z :=
    ⟨360000*k, (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      (Nat.le_self_pow (by decide) _)⟩
  let z := Nat.find poss
  have up : 360000*k ≤ start z := Nat.find_spec poss
  have wt : w < z := by
    by_contra! hw
    have hk' : 0 < k := (Nat.pow_pos (Nat.pow_pos hz.pos)).trans_le hk
    have ht : start z ≤ start w := Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _
    omega
  have hz' : Huge z := ⟨hz.big.trans wt.le,hz.enough.trans wt.le⟩
  have zp := hz'.big
  have prev : start (z-1) ≤ 360000*k := Nat.le_of_not_ge (Nat.find_min poss (show z-1 < z by omega))
  have top : start z ≤ boundC*k := by
    have hh : start z ≤ start (2*(z-1)) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
    unfold start at *
    rw [← pow_mul,← pow_mul,mul_pow] at hh
    rw [← pow_mul]
    rw [← pow_mul] at prev
    apply hh.trans
    apply le_trans (Nat.mul_le_mul_left _ prev)
    change 2^2000 * (360000*k) ≤ (360000 * 2^2000)*k
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  refine ⟨z^10,hz'.power,choices hz',?_,up,top⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < boundC from
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have factor : boundC ≤ z^200 := by
    have h2 : boundC ≤ (10^12)^200 := by decide +kernel
    exact h2.trans (Nat.pow_le_pow_left zp _)
  apply le_trans (Nat.mul_le_mul_right _ factor)
  unfold start at top
  rw [← pow_mul, ← pow_add]
  rw [← pow_mul] at top
  exact top

#print axioms scales
end E1189.Simple
