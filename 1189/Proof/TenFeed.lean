import TenBlocks
import TenBudget
import TenBaselineQuick
import WideMass
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {a : Choice u} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}
set_option exponentiation.threshold 50000

theorem range_fit (hz : Huge w) (hw : s^(2*s) ≤ w) (hk : Wide.start w ≤ k) :
    ∃ u, Huge u ∧ s^(2*s) ≤ u ∧ Nonempty (Choice u) ∧ u^2390 ≤ k ∧ 387*k ≤ 10*u^2400 ∧
      101*u^2400 ≤ 400*(979*k/100) := by
  have poss : ∃ z, 387*k ≤ 10*Wide.start z :=
    ⟨387*k, ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 2400 ≠ 0) _)).trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  let z := Nat.find poss
  have up : 387*k ≤ 10*Wide.start z := Nat.find_spec poss
  have wt : w < z := by
    by_contra! hw
    have hk' : 0 < k := (Nat.pow_pos (Nat.pow_pos hz.pos)).trans_le hk
    have ht : Wide.start z ≤ Wide.start w := Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _
    omega
  have hz' : Huge z := ⟨hz.big.trans wt.le,hz.enough.trans wt.le⟩
  have zp := hz'.big
  have prev : 10*Wide.start (z-1) ≤ 387*k := Nat.le_of_not_ge
    (Nat.find_min poss (show z-1 < z by omega))
  have hit : 101*Wide.start z ≤ 400*(979*k/100) := by
    have := step_ratio zp
    have uk : w ≤ k := ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 2400 ≠ 0) _)).trans hk
    have hp := hz.big
    omega
  have top : Wide.start z ≤ 40*k := by omega
  refine ⟨z^20,hz'.power,(hw.trans wt.le).trans (Nat.le_self_pow (by decide) _),choices hz',?_,up,hit⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 40 by decide)
  have factor : 40 ≤ z^200 := by
    exact (le_trans (by decide : 40 ≤ 10^12) zp).trans (Nat.le_self_pow (by decide) z)
  apply le_trans (Nat.mul_le_mul_right _ factor)
  unfold Wide.start at top
  rw [← pow_mul, ← pow_add]
  rw [← pow_mul] at top
  exact top

theorem foundationTen (h : Huge u) (a : Choice u) (hx : 101*u^2400≤400*x) :
    Foundation (WideBase.ns a.E (u^600)) (WideBase.expo (u^600)) (2*u^600) x := by
  have old := startBase h.big a.E_card a.E_large
  refine ⟨old.order,old.primes,old.expo,old.bound,old.height.trans ?_,old.enough⟩
  have := Bigger h (show 1203<2400 by decide)
  omega

theorem feedTen (h : Huge u) (a : Choice u) (rhi : ∀ p,R p ≤ topR p)
    (atp : allowed p₀ t) (hx : 101*u^2400≤400*x) :
    (form a R t).Feed (WideBase.ns a.E (u^600)) (WideBase.expo (u^600)) x
      ((form a R t).H 0) (fun _ => 0) := by
  let d := form a R t
  have large := largeWidth h a R t
  have cp := cop h a R t
  have pin := selectorRows h a R t
  have baseOk := foundationTen h a hx
  refine ⟨large,cp,apart h a R t,pin.1,?_,?_,enoughStock h a rhi atp hx⟩
  · intro n hn
    have pos : 0<d.H 0 := (Nat.pow_pos h.pos).trans_le (a.prod 0).1
    apply (Nat.le_div_iff_mul_le pos).mpr
    have lim := (baseOk.bound n hn).trans (show 2*u^600≤u^601 by
      have := Bigger h (show 600 < 601 by decide)
      omega)
    exact maxSmall h hx lim (a.prod 0).2 (by decide)
  · intro r hr
    by_cases he : r = (form a R t).H 0
    · subst r
      simpa using (WideBase.length_le a.E (u^600)).trans pin.2
    simp [he]

#print axioms range_fit
#print axioms feedTen
end E1189.Ten
