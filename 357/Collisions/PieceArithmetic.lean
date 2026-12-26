import APCubic

namespace Credit357

/-- Convert the cubic estimate on a clean progression into a bound whose
right side can be summed over disjoint pieces. -/
theorem piece_arithmetic {a d w n T L : ℕ} (dp : 0 < d)
    (inside : d*(a+w) ≤ n) (sq : 6400*n ≤ L*L)
    (cub : w^3 ≤ (2*a+w)*1*max (2240*d*w) (3200*d^2*T)) :
    w*w ≤ L*(w+d*w+T) := by
  have span : d*(2*a+w) ≤ 2*n := by
    rw [Nat.mul_add, Nat.mul_left_comm d 2]
    rw [Nat.mul_add] at inside
    omega
  have mx : max (2240*d*w) (3200*d^2*T) ≤ 3200*d*(w+d*T) := by
    apply max_le
    · exact Nat.mul_le_mul (Nat.mul_le_mul_right d (by decide)) (Nat.le_add_right _ _)
    · calc
        3200*d^2*T = 3200*d*(d*T) := by rw [Nat.pow_two]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have cube : w^3 ≤ L*L*(w+d*T) := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [Nat.mul_one] at cub
    calc
      _ ≤ d*((2*a+w)*max (2240*d*w) (3200*d^2*T)) := Nat.mul_le_mul_left _ cub
      _ = d*(2*a+w)*max (2240*d*w) (3200*d^2*T) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2*n)*(3200*d*(w+d*T)) := Nat.mul_le_mul span mx
      _ = d*(6400*n*(w+d*T)) := by rw [show 6400=2*3200 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sq)
  let z := w+d*w+T
  have product : (w+d*T)*w ≤ z*z := by
    calc
      _ = w*w + d*w*T := by rw [Nat.add_mul,Nat.mul_right_comm d T w]
      _ ≤ w*z + d*w*z := Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold z; omega))
        (Nat.mul_le_mul_left _ (by unfold z; omega))
      _ = (w+d*w)*z := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have square : (w*w)*(w*w) ≤ (L*z)*(L*z) := by
    calc
      _ = w^3*w := by rw [Nat.pow_succ,Nat.pow_two]; ac_rfl
      _ ≤ L*L*(w+d*T)*w := Nat.mul_le_mul_right w cube
      _ = L*L*((w+d*T)*w) := Nat.mul_assoc _ _ _
      _ ≤ L*L*(z*z) := Nat.mul_le_mul_left _ product
      _ = _ := by ac_rfl
  by_contra! h
  have pos : 0 < w*w := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  exact (Nat.not_lt_of_ge square) ((Nat.mul_le_mul_left (L*z) h.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right h pos))

#print axioms piece_arithmetic
end Credit357
