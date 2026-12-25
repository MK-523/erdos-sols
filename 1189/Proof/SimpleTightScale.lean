import SimpleScale

/-! # Adjacent scales differ by at most one part in 360000 -/
namespace E1189.Simple
set_option exponentiation.threshold 2100
set_option maxHeartbeats 2400000
variable {z w k : ℕ}

/-- Bernoulli's inequality on a unit interval, with denominators cleared. -/
theorem scale_step (n : ℕ) (z : ℕ) :
    (z + 1)^(n+1) ≤ (z + 1) * z^n + n * (z + 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have upper : z^n ≤ (z+1)^n := Nat.pow_le_pow_left (Nat.le_succ _) n
    calc
      _ ≤ ((z+1)*z^n + n*(z+1)^n)*(z+1) := by
        rw [pow_succ _ (n+1)]; exact Nat.mul_le_mul_right _ ih
      _ = (z+1)*z^(n+1) + (z+1)*z^n + n*(z+1)^(n+1) := by
        rw [add_mul,mul_add,mul_one,pow_succ,pow_succ,← mul_assoc,← mul_assoc]
      _ ≤ (z+1)*z^(n+1) + (z+1)*(z+1)^n + n*(z+1)^(n+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _) _
      _ = _ := by rw [← pow_succ' _ n,Nat.succ_mul n,add_assoc,add_comm ((z+1)^(n+1))]

theorem step_ratio (hz : 10^12 ≤ z) :
    360000 * start z ≤ 360001 * start (z-1) := by
  have bern := scale_step 2000 (z-1)
  rw [Nat.sub_add_cancel (by omega), pow_succ'] at bern
  have sm : 360001 * 2000 ≤ z := by omega
  have h := Nat.mul_le_mul_right (z^2000) sm
  have g := Nat.mul_le_mul_left 360001 bern
  unfold start
  rw [← pow_mul,← pow_mul]
  change 360000 * z^2000 ≤ 360001 * (z-1)^2000
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z by omega)
  rw [Nat.mul_left_comm, Nat.mul_left_comm z]
  rw [Nat.mul_assoc] at h
  omega

theorem tight_scales (hz : Huge w) (hk : start w ≤ k) :
    ∃ u, Huge u ∧ Nonempty (Choice u) ∧ u^180 ≤ k ∧ 360000*k ≤ u^200 ∧
      u^200 ≤ 360001*k := by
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
  have prev : start (z-1) ≤ 360000*k := Nat.le_of_not_ge
    (Nat.find_min poss (show z-1 < z by omega))
  have top : start z ≤ 360001*k := by
    have := step_ratio zp
    omega
  refine ⟨z^10,hz'.power,choices hz',?_,up,top⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 360001 by decide)
  have factor : 360001 ≤ z^200 := by
    exact (le_trans (by decide : 360001 ≤ 10^12) zp).trans (Nat.le_self_pow (by decide) z)
  apply le_trans (Nat.mul_le_mul_right _ factor)
  unfold start at top
  rw [← pow_mul, ← pow_add]
  rw [← pow_mul] at top
  exact top

#print axioms tight_scales
end E1189.Simple
