import WideAssembly

/-! # A lower bound on the contribution of small primes to a factorial -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {u z n j : ℕ} {E : Finset ℕ}

private theorem blocks (m t : ℕ) :
    m.factorial^t ∣ (m*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,pow_succ]
    exact dvd_trans (mul_dvd_mul ih (dvd_refl _))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem blockLower (h : Huge u) :
    u^(598*(u^599-u^598)) ≤ (u^599).factorial := by
  have low := Nat.pow_le_pow_right h.pos (by decide : 598 ≤ 599)
  have t := Nat.factorial_mul_pow_le_factorial (m:=u^598) (n:=u^599-u^598)
  rw [Nat.add_sub_of_le low] at t
  rw [Nat.pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans t)

theorem reserve (h : Huge u) (lo : u^600 ≤ z) :
    u^(597*z) ≤ (u^599).factorial^(z/u^599) := by
  let t := z/u^599
  have a : 10000 * u^598 ≤ u^599 :=
    (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 10^12)).trans (Bigger h (by decide))
  have b : 10000 * u^599 ≤ z :=
    (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 10^12)).trans
      ((Bigger h (show 599 < 600 by decide)).trans lo)
  have c : 10000*(u^598*t) ≤ z := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right t a).trans (Nat.mul_div_le z (u^599))
  have d : z < u^599*(t+1) := Nat.lt_mul_div_succ z (Nat.pow_pos h.pos)
  rw [Nat.mul_add,Nat.mul_one] at d
  have e : 597*z ≤ 598*(u^599-u^598)*t := by
    rw [Nat.mul_assoc,Nat.sub_mul]
    omega
  exact (Nat.pow_le_pow_right h.pos e).trans
    (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (blockLower h) t)

def larger (u z : ℕ) := z.factorial.primeFactors.filter fun p => u^600 < p

theorem bad_cost (h : Huge u) (lo : u^600 ≤ z) (hi : z ≤ u^800) (hz : z ≤ u^j) :
    597*z + 600*(∑ p ∈ larger u z,z/p) ≤ j*z := by
  let F := ∏ p ∈ larger u z, p ^ z.factorial.factorization p
  have div : F ∣ z.factorial := by
    have id := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero z)
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) id.dvd
  have cop : ((u^599).factorial^(z/u^599)).Coprime F := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pr,lt⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors pr
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro dv
    exact (not_le_of_gt lt) ((primeFactor_le prime dv).trans
      (Nat.pow_le_pow_right h.pos (by decide)))
  have le : u^(600*(∑ p ∈ larger u z,z/p)) ≤ F := by
    rw [Nat.pow_mul,←prod_pow_eq_pow_sum]
    apply prod_le_prod'
    intro p hp
    obtain ⟨pr,lt⟩ := mem_filter.mp hp
    have large : z < p*p := by
      refine hi.trans_lt (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_lt_of_lt lt lt))
      rw [← pow_add]
      exact Nat.pow_le_pow_right h.pos (by decide)
    rw [valLarge (Nat.prime_of_mem_primeFactors pr) large]
    exact Nat.pow_le_pow_left lt.le _
  have flat := dvd_trans (blocks (u^599) (z/u^599))
    (Nat.factorial_dvd_factorial (Nat.mul_div_le z (u^599)))
  apply (Nat.pow_le_pow_iff_right (by have := h.big; omega : 1 < u)).mp
  rw [Nat.pow_add,Nat.pow_mul u j]
  exact (Nat.mul_le_mul (reserve h lo) le).trans
    ((Nat.le_of_dvd (Nat.factorial_pos z) (cop.mul_dvd_of_dvd_of_dvd flat div)).trans
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hz z)))

#print axioms bad_cost
end E1189.Ten
