import Init
namespace E552.Reserve
variable {q n m r s k : Nat}

private theorem upper (q n : Nat) : (q-n)*(q+1)^n ≤ q*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases small : q ≤ n+1
    · rw [Nat.sub_eq_zero_of_le small,Nat.zero_mul]; omega
    have t : (q-(n+1))*(q+1) ≤ (q-n)*q := by
      have h := Nat.add_mul (q-(n+1)) 1 q
      rw [show q-(n+1)+1=q-n by omega,Nat.one_mul] at h
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ t)
      (by rw [Nat.mul_right_comm (q-n) q]; simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left q ih)

private theorem lower (q n : Nat) : (q+n)*q^n ≤ q*(q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : (q+(n+1))*q ≤ (q+n)*(q+1) := by
      rw [← Nat.add_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc, Nat.mul_left_comm q (q+1)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ t)
      (by rw [Nat.mul_right_comm (q+n) (q+1)]; simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
        using Nat.mul_le_mul_left (q+1) ih)

theorem upper_tail (hq : 0<q) (half : q=2*m)
    (cap : n≤q*r) : (q+1)^n ≤ 2^(2*r)*q^n := by
  have base : (q+1)^m ≤ 2*q^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
    rw [← Nat.mul_assoc,show m*2=q by omega]
    have h := upper q m
    rw [show q-m=m by omega] at h
    exact h
  have tot := Nat.pow_le_pow_left base (2*r)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,show m*(2*r)=q*r by
    rw [← Nat.mul_assoc,show m*2=q by omega]] at tot
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le cap
  rw [ha,Nat.pow_add,Nat.pow_add q] at tot
  apply Nat.le_of_mul_le_mul_right _ (show 0<q^a by exact Nat.pow_pos hq)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ q) a)) tot

theorem lower_tail (hq : 0<q) (size : 4*q*s≤n) :
    2^(2*s)*(2*q-1)^n ≤ (2*q)^n := by
  have base : 2*(2*q-1)^(2*q) ≤ (2*q)^(2*q) := by
    have h := lower (2*q-1) (2*q)
    rw [Nat.sub_add_cancel (show 1≤2*q by omega)] at h
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*q-1 by omega)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h
  have tot := Nat.pow_le_pow_left base (2*s)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
    show 2*q*(2*s)=4*q*s by rw [Nat.mul_mul_mul_comm]; simp [Nat.mul_assoc]] at tot
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le size
  rw [ha,Nat.pow_add (2*q-1),Nat.pow_add (2*q),← Nat.mul_assoc]
  exact Nat.mul_le_mul tot (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

end E552.Reserve
