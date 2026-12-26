import ThinLayers

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {k g a b m h w p j : Nat}

private theorem sq_allow (low : k ≤ g+w) (high : g ≤ k) :
    k*k ≤ g*g + (w+w)*k := by
  calc
    _ ≤ (g+w)*k := Nat.mul_le_mul_right k low
    _ = k*g+w*k := by rw [Nat.add_mul,Nat.mul_comm g k]
    _ ≤ (g+w)*g+w*k := Nat.add_le_add_right (Nat.mul_le_mul_right g low) _
    _ ≤ _ := by
      rw [Nat.add_mul, Nat.add_mul w w]
      have := Nat.mul_le_mul_left w high
      omega

/-- A separator of size at most wk bounds the size of the deleted
neighborhood of the smaller part. -/
theorem small_image (size : a+b+h=k^2) (ab : a ≤ b)
    (low : k ≤ g+w) (high : g ≤ k)
    (large : 64*(w+1)*(w+1) < k) (cheap : h ≤ w*k)
    (am : a ≤ m) (bound : m*(g*g) ≤ (a+h)*(m+g)) :
    m*k < h+k := by
  have kp : 0 < k := by omega
  have kw : 64*(w+1) < k := by
    rw [Nat.mul_add, Nat.mul_one] at large
    omega
  have small : 4*((w+w)*k+(a+h)+k) ≤ 3*(k*k) := by
    rw [Nat.pow_two] at size
    have eq : (w+w)*k=w*k+w*k := Nat.add_mul _ _ _
    have big := Nat.mul_le_mul_right k (show 16*w+16 ≤ k by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at big
    omega
  have basic : m*(k*k) ≤ m*((w+w)*k+(a+h)+k) + h*k := by
    calc
      _ ≤ m*(g*g+(w+w)*k) := Nat.mul_le_mul_left m (sq_allow low high)
      _ ≤ (a+h)*(m+k) + m*((w+w)*k) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.le_trans bound
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left high _))) _
      _ ≤ _ := by
        rw [Nat.mul_add (a+h),Nat.add_mul a h k,Nat.mul_comm (a+h) m,
          Nat.mul_add m _ k,Nat.mul_add m _ (a+h)]
        have := Nat.mul_le_mul_right k am
        omega
  have mw : m ≤ 4*w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos kp kp)
    have pre := Nat.mul_le_mul_left m small
    rw [Nat.mul_left_comm m 4, Nat.mul_left_comm m 3] at pre
    have big := Nat.mul_le_mul_right k cheap
    rw [Nat.mul_assoc w] at big
    rw [Nat.mul_assoc 4]
    omega
  have upper : (w+w)*k+(a+h)+k ≤ (4*(w+1))*k := by
    have e := Nat.mul_le_mul_right k (show w+w+1+w+1 ≤ 4*(w+1) by omega)
    simp only [Nat.add_mul, Nat.one_mul] at e ⊢
    omega
  have err : m*((w+w)*k+(a+h)+k) < k*k := by
    have mult : m*(4*(w+1)) < k := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4*m ≤ 64*(w+1) by omega)) large
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m upper)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right mult kp)
  suffices m*k*k < (h+k)*k from Nat.lt_of_mul_lt_mul_right this
  rw [Nat.mul_assoc m,Nat.add_mul]
  omega

end E552.Thin
