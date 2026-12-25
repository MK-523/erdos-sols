import PureDef
/-! Counting binary digits in concatenated words and in a block encoding a nonzero value. -/
namespace E1189.Pure

theorem pop_bit (n : ℕ) : pop n = n%2 + pop (n/2) := by
  by_cases h : n = 0
  · simp [h]
  rw [pop,Nat.digits_of_two_le_of_pos le_rfl (Nat.pos_of_ne_zero h),List.sum_cons]
  rfl

theorem pop_join {w a b : ℕ} (ha : a < 2^w) :
    pop (a + 2^w*b) = pop a + pop b := by
  induction w generalizing a with
  | zero =>
    have h : a = 0 := by rw [pow_zero] at ha; omega
    simp [h,pop]
  | succ w ih =>
    have h : a/2 < 2^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      rwa [←pow_succ]
    rw [pop_bit (a+_),pop_bit a,pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide),ih h,Nat.add_assoc]

theorem pop_pair {w a b : ℕ} (h : a+b+1 = 2^w) : pop a + pop b = w := by
  induction w generalizing a b with
  | zero =>
    rw [pow_zero] at h
    simp [show a=0 by omega,show b=0 by omega,pop]
  | succ w ih =>
    rw [pow_succ] at h
    have t := ih (a:=a/2) (b:=b/2) (by omega)
    rw [pop_bit a,pop_bit b]
    omega

theorem pop_stamp {w z : ℕ} (hz : z < 2^w) :
    pop ((2^w-1)*z) = if z=0 then 0 else w := by
  cases z with
  | zero => simp [pop]
  | succ z =>
    have e : (2^w-1)*(z+1) = (2^w-1-z) + 2^w*z := by
      rw [Nat.sub_mul,Nat.mul_succ,Nat.one_mul]
      omega
    rw [if_neg (Nat.succ_ne_zero _),e,pop_join (by omega : 2^w-1-z < 2^w)]
    exact pop_pair (by omega)

#print axioms pop_join
#print axioms pop_stamp
end E1189.Pure
