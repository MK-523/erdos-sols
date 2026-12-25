import Exact
import Mathlib.Data.Nat.Sqrt

/-! An integer root with an explicit multiplicative error bound. -/
namespace E1189.Root

private theorem inverse_bernoulli {b k : ℕ} (hk : k ≤ b) :
    (b - k) * (b + 1)^k ≤ b^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (b - (k + 1)) * (b + 1) ≤ (b - k) * b := by
      have heq : b - k = (b - (k + 1)) + 1 := by omega
      rw [heq, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    calc
      (b - (k + 1)) * (b + 1)^(k+1)
          = ((b - (k + 1)) * (b + 1)) * (b + 1)^k := by
              rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm ((b+1)^k)]
      _ ≤ ((b - k) * b) * (b + 1)^k := Nat.mul_le_mul_right _ hstep
      _ = ((b - k) * (b + 1)^k) * b := by ring
      _ ≤ b^(k+1) * b := Nat.mul_le_mul_right _ (ih (by omega))
      _ = b^(k+1+1) := (Nat.pow_succ _ _).symm

private theorem step_bound {b k s : ℕ} (hb : 0 < b) (hk : k ≤ b) (hks : k*s ≤ b) :
    (s-1) * (b+1)^k ≤ s * b^k := by
  have hscale : b * (s-1) ≤ (b-k) * s := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul]
    omega
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * ((s-1) * (b+1)^k) = (b * (s-1)) * (b+1)^k := by rw [Nat.mul_assoc]
    _ ≤ ((b-k) * s) * (b+1)^k := Nat.mul_le_mul_right _ hscale
    _ = s * ((b-k) * (b+1)^k) := by ring
    _ ≤ s * b^(k+1) := Nat.mul_le_mul_left _ (inverse_bernoulli hk)
    _ = b * (s * b^k) := by rw [Nat.pow_succ]; ring

/-- Choose the largest integer whose (2r)-th power does not exceed n. -/
theorem approx {n s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hn : (s^(2*s) + 2*r*s + 2)^(2*r) ≤ n) :
    ∃ b : ℕ, 2 ≤ b ∧ s^(2*s) ≤ b ∧ b^(2*r) ≤ n ∧ n.sqrt ≤ 2*b^r ∧
      (s-1)*n ≤ s*b^(2*r) := by
  let P : ℕ → Prop := fun i => i^(2*r) ≤ n
  have hexp : 2*r ≠ 0 := by omega
  have hbase := (Nat.le_self_pow hexp _).trans hn
  let b := Nat.findGreatest P n
  have hlow : s^(2*s) + 2*r*s + 2 ≤ b := Nat.le_findGreatest (P := P) hbase hn
  have hp : b^(2*r) ≤ n := Nat.findGreatest_spec (P := P) hbase hn
  have hnext : n < (b+1)^(2*r) := by
    apply Nat.lt_of_not_ge
    intro h
    have hle := (Nat.le_self_pow hexp _).trans h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self b) hle h
  have hprod : 2*r*2 ≤ 2*r*s := Nat.mul_le_mul_left _ hs
  have hkb : 2*r ≤ b := by omega
  refine ⟨b, by omega, by omega, hp, ?_, ?_⟩
  · have hsq : n.sqrt < (b+1)^r := by
      apply Nat.sqrt_lt'.mpr
      rw [← Nat.pow_mul, Nat.mul_comm r 2]
      exact hnext
    have hh := step_bound (b := b) (s := 2) (k := r) (by omega) (by omega) (by omega)
    rw [show 2 - 1 = (1 : ℕ) by rfl, Nat.one_mul] at hh
    exact hsq.le.trans hh
  · exact (Nat.mul_le_mul_left (s-1) hnext.le).trans (step_bound (by omega) hkb (by omega))

end E1189.Root
