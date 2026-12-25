import SimpleSharper
import SimpleTightScale
import SimpleAssembly
import SimpleResult

/-! # Upper bound 26241k by the sharper band estimate -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 2100
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

theorem sharper_scales (hz : Huge w) (hw : s^(2*s) ≤ w) (hk : start w ≤ k) :
    ∃ u, Huge u ∧ s^(2*s) ≤ u ∧ Nonempty (Choice u) ∧ u^180 ≤ k ∧ 104961*k ≤ 4 * u^200 ∧
      u^200 ≤ 26241*k := by
  have poss : ∃ z, 104961*k ≤ 4 * start z :=
    ⟨104961*k, (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      ((Nat.le_self_pow (by decide : 200 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))⟩
  let z := Nat.find poss
  have up : 104961*k ≤ 4 * start z := Nat.find_spec poss
  have wt : w < z := by
    by_contra! hw
    have hk' : 0 < k := (Nat.pow_pos (Nat.pow_pos hz.pos)).trans_le hk
    have ht : start z ≤ start w := Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _
    omega
  have hz' : Huge z := ⟨hz.big.trans wt.le,hz.enough.trans wt.le⟩
  have zp := hz'.big
  have prev : 4 * start (z-1) ≤ 104961*k := Nat.le_of_not_ge
    (Nat.find_min poss (show z-1 < z by omega))
  have top : start z ≤ 26241*k := by
    have := step_ratio zp
    omega
  refine ⟨z^10,hz'.power,(hw.trans wt.le).trans (Nat.le_self_pow (by decide) _),choices hz',?_,up,top⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 26241 by decide)
  have factor : 26241 ≤ z^200 := by
    exact (le_trans (by decide : 26241 ≤ 10^12) zp).trans (Nat.le_self_pow (by decide) z)
  apply le_trans (Nat.mul_le_mul_right _ factor)
  unfold start at top
  rw [← pow_mul, ← pow_add]
  rw [← pow_mul] at top
  exact top

#print axioms sharper_scales
end E1189.Simple

