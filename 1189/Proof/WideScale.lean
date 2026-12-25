import WidePrimes
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 2100
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}


theorem Huge.power (h : Huge w) : Huge (w^20) :=
  ⟨h.big.trans (Nat.le_self_pow (by decide) _),h.enough.trans (Nat.le_self_pow (by decide) _)⟩

abbrev Aux := Fin 17 ⊕ (Fin 17 × Fin 20) ⊕ Unit

structure Choice (u : ℕ) where
  f : Aux ↪ ℕ
  prime : ∀ j, Nat.Prime (f j)
  large : ∀ j, 100000 ≤ f j
  small : ∀ j, f j ≤ u^60
  prod : ∀ i : Fin 17, u^1194 ≤ (∏ j : Fin 20, f (.inr (.inl (i,j)))) ∧
    (∏ j : Fin 20, f (.inr (.inl (i,j)))) ≤ u^1195

theorem aux_card : Fintype.card Aux = 358 := by
  simp [Aux,Fintype.card_sum,Fintype.card_prod]

theorem choices (h : Huge w) : Nonempty (Choice (w^20)) := by
  have count : Fintype.card Aux ≤ Fintype.card (band w 1194) := by
    rw [aux_card,Fintype.card_coe]
    have t := band_card h (by decide : 1 ≤ 1194) (by decide)
    have ha := Bigger h (show 0 < 1194 by decide)
    rw [pow_zero] at ha
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le count
  let f := g.trans (Function.Embedding.subtype (· ∈ band w 1194))
  have mem (j : Aux) : f j ∈ band w 1194 := (g j).property
  refine ⟨f,fun j => (mem_band.mp (mem j)).1,?_,?_,?_⟩
  · intro j
    exact (le_trans (by decide : 100000 ≤ 10^12) h.big).trans
      ((Nat.le_self_pow (by decide : 1194 ≠ 0) _).trans (mem_band.mp (mem j)).2.1.le)
  · intro j
    rw [← pow_mul]
    exact (mem_band.mp (mem j)).2.2.trans (Nat.pow_le_pow_right h.pos (by decide))
  · intro i
    constructor
    · calc
        _ = ∏ _ : Fin 20, w^1194 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul]
        _ ≤ _ := prod_le_prod' (fun j _ => (mem_band.mp (mem (.inr (.inl (i,j))))).2.1.le)
    · calc
        _ ≤ ∏ _ : Fin 20, w^1195 := prod_le_prod' (fun j _ =>
          (mem_band.mp (mem (.inr (.inl (i,j))))).2.2)
        _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul]


def start (z : ℕ) := (z^20)^2400
#print axioms choices
end E1189.Wide
