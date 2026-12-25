import TenSupplyFact

/-! # Controlling excluded powers of primes at most the base cutoff -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {u z n j : ℕ} {E : Finset ℕ}

def powerLoss (u z : ℕ) :=
  (Icc 2 (u^400)).biUnion fun p => multiplesTo z (p^(WideBase.expo (u^600) p+1))

theorem small_loss (h : Huge u) (z : ℕ) :
    10000 * (powerLoss u z).card ≤ z := by
  have est : (powerLoss u z).card ≤ u^400 * (z/u^600) := by
    apply card_biUnion_le.trans
    refine le_trans (sum_le_card_nsmul _ _ (z/u^600) ?_) ?_
    · intro p hp
      have l : 2*u^600 < p^(WideBase.expo (u^600) p+1) :=
        Nat.lt_pow_succ_log_self (show 1 < p from (mem_Icc.mp hp).1) _
      exact card_image_le.trans ((card_range _).le.trans
        (Nat.div_le_div_left (by omega) (Nat.pow_pos h.pos)))
    · rw [smul_eq_mul,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
  apply (Nat.mul_le_mul_left _ est).trans
  rw [← Nat.mul_assoc]
  have l : 10000*u^400 ≤ u^600 :=
    (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 10^12)).trans (Bigger h (by decide))
  exact (Nat.mul_le_mul_right _ l).trans (Nat.mul_div_le _ _)

theorem power_success (hz : z ≤ u^800) {v : ℕ} (hv : 0 < v) (sz : v ≤ z)
    (avoid : v ∉ powerLoss u z) (small : ∀ p, p.Prime → p ∣ v → p ≤ u^600)
    (missing : ∀ p ∈ E, ¬p ∣ v) :
    v ∣ D (WideBase.expo (u^600)) (WideBase.ns E (u^600)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  by_cases j0 : j = 0
  · simp [j0]
  have pv := dvd_trans (dvd_pow_self _ j0) hj
  have psmall := small p hp pv
  have good : p ∈ WideBase.ns E (u^600) :=
    WideBase.mem_ns.mpr ⟨hp,psmall,fun e => missing _ e pv⟩
  have exp : j ≤ WideBase.expo (u^600) p := by
    by_contra! h
    have l : 2*u^600 < p^(WideBase.expo (u^600) p+1) :=
      Nat.lt_pow_succ_log_self hp.one_lt _
    have large : 2 ≤ j := by
      by_contra! h2
      have he : p^(WideBase.expo (u^600) p+1) ≤ p :=
        (Nat.pow_le_pow_right hp.pos (by omega : WideBase.expo (u^600) p+1 ≤ 1)).trans_eq
          (pow_one p)
      omega
    have upper : p ≤ u^400 := by
      by_contra! contra
      have t : p^2 ≤ u^800 := (Nat.pow_le_pow_right hp.pos large).trans
        ((Nat.le_of_dvd hv hj).trans (sz.trans hz))
      have opp : u^800 < p^2 := by
        rw [show (800:ℕ) = 400*2 by decide,Nat.pow_mul]
        exact Nat.pow_lt_pow_left contra (by decide)
      exact (not_le_of_gt opp) t
    exact avoid (mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hp.two_le,upper⟩,
      multiple_mem hv sz (dvd_trans (Nat.pow_dvd_pow _ h) hj)⟩)
  exact dvd_trans (Nat.pow_dvd_pow _ exp) (top_dvd _ good)

#print axioms power_success
end E1189.Ten
