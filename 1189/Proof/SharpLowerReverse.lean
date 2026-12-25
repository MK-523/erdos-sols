import WideResult

/-! # The complementary factorial estimate without a prime number theorem. -/
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 2000000
variable {b i r n p y : ℕ}

private theorem divides_blocks (m t : ℕ) : m.factorial^t ∣ (m*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,pow_succ]
    exact dvd_trans (mul_dvd_mul ih (dvd_refl _))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem pays_base (hr : 2 ≤ r) (hb : r ≤ b) :
    b^((r-2)*b^r) ≤ (b^r).factorial := by
  have bp : 0 < b := by omega
  have low := Nat.pow_le_pow_right bp (show r-1 ≤ r by omega)
  have t := Nat.factorial_mul_pow_le_factorial (m:=b^(r-1)) (n:=b^r-b^(r-1))
  rw [Nat.add_sub_of_le low] at t
  have gap : (r-1)*b^(r-1) ≤ b^r := by
    apply (Nat.mul_le_mul_right _ (show r-1 ≤ b by omega)).trans
    rw [←pow_succ', Nat.sub_add_cancel (by omega)]
  have ee : (r-2)*b^r ≤ (r-1)*(b^r-b^(r-1)) := by
    rw [Nat.mul_sub, Nat.sub_mul r 2, Nat.sub_mul r 1, one_mul]
    omega
  apply (Nat.pow_le_pow_right bp ee).trans
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans t)

private theorem floor_exp {p y : ℕ} (hp : p.Prime) :
    y / p ≤ y.factorial.factorization p := by
  have lt := Nat.lt_pow_succ_log_self hp.one_lt y
  have bound := lt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
  rw [factorialSum hp bound]
  exact (show y / p ≤ y / p^1 by simp).trans
    (single_le_sum (f:=fun i => y / p^i) (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p y+1+1) by simp))

/-- Unwinding the weighted factorial bound for any specified prime set. -/
theorem weighted_cap (hr : 2 ≤ r) (hb : r ≤ b) (hy : y = b^(r+i+1))
    (A : Finset ℕ) (h : ∀ p ∈ A, p.Prime ∧ b^r < p ∧ p ≤ y) :
    (∑ p ∈ A, Nat.log b (p-1) * (y/p)) ≤ (i+3)*y := by
  let F := ∏ p ∈ A, p ^ y.factorial.factorization p
  have div : F ∣ y.factorial := by
    have id := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero y)
    apply dvd_trans _ id.dvd
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨pr,_,hi⟩ := h p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos hi,Nat.factorial_ne_zero _⟩
  have cop : ((b^r).factorial^(b^(i+1))).Coprime F := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨prime,lt,_⟩ := h p hp
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro dv
    exact lt.not_ge (primeFactor_le prime dv)
  have le : b^(∑ p ∈ A, Nat.log b (p-1) * (y/p)) ≤ F := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_le_prod'
    intro p hp
    obtain ⟨pr,_,_⟩ := h p hp
    have pos := pr.one_lt
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.pow_log_le_self b (by omega : p-1 ≠ 0)).trans
      (Nat.sub_le _ _)) _).trans (Nat.pow_le_pow_right pr.pos (floor_exp pr))
  have fac : y = b^r*b^(i+1) := by rw [hy,add_assoc,pow_add]
  have flat := divides_blocks (b^r) (b^(i+1))
  rw [←fac] at flat
  have base : b^((r-2)*y) ≤ (b^r).factorial^(b^(i+1)) := by
    rw [fac,←mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left (pays_base hr hb) _
  have both := (Nat.mul_le_mul base le).trans
    ((Nat.le_of_dvd (Nat.factorial_pos y) (cop.mul_dvd_of_dvd_of_dvd flat div)).trans
    ((Nat.factorial_le_pow y).trans (Nat.pow_le_pow_left hy.le y)))
  rw [←pow_add,←pow_mul] at both
  have eq := (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp both
  rw [show r+i+1=(r-2)+(i+3) by omega,Nat.add_mul] at eq
  exact Nat.le_of_add_le_add_left eq

end E1189.FactorialSieve
