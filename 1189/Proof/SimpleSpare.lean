import SimpleRowsCapacity
import MultiplicityPower

/-! # Surplus multiplier choices for the cross-group products -/
noncomputable section
namespace E1189.Construct.Data.SimpleRows
open Finset Chain
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {P : Type} [Fintype P] [LinearOrder P]
  {d : Data (Fin 2) P Unit} {u : ℕ} (h : d.SimpleRows u)
  {e : ℕ → ℕ} {ns : List ℕ}

include h
theorem abundant (dense : ∀ z ≤ u^46, z ≤ 2 * (Digits.available e ns z).card)
    (p q : P) (ne : d.p p * d.p q ≠ d.H 0) :
    d.R p * d.R q + slack (d.R p * d.R q) ≤
        (stockAt e ns (u^200) (d.p p * d.p q)).card ∧
    (Digits.mandatory e ns (fun _ => 0) (d.H 0) (d.p p * d.p q)).card ≤
        slack (d.R p * d.R q) := by
  constructor
  · have size : 4 * (d.R p * d.R q) ≤ u^46 := by
      apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (h.Rhi p) (h.Rhi q))).trans
      rw [← pow_add]
      have ine : 4 ≤ u := by have := h.hu; omega
      apply (Nat.mul_le_mul_right _ ine).trans
      rw [← pow_succ']
      exact h.power (by decide)
    have fits : 4 * (d.R p * d.R q) * (d.p p * d.p q) ≤ u^200 := by
      rw [show 4 * (d.R p * d.R q) * (d.p p * d.p q) =
          (2 * d.R p * d.p p) * (2 * d.R q * d.p q) by
            rw [show 4 = 2 * 2 by decide]
            ac_rfl]
      apply (Nat.mul_le_mul (h.scale p) (h.scale q)).trans
      rw [← pow_add]
    have pos (a : P) : 0 < d.p a := Nat.zero_lt_of_lt (h.large (d.bigIx a))
    apply le_trans _ (stock_le (Nat.mul_pos (pos p) (pos q)) fits)
    have good := dense _ size
    unfold slack
    omega
  · apply (Digits.mandatory_card e ns (fun _ => 0) _ _).trans
    simp [ne]

#print axioms abundant
end E1189.Construct.Data.SimpleRows

