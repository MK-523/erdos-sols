import APDensity

/-! A neighborhood of any arithmetic progression. Small collision counts
force a positive density of defective cells on macroscopic scales. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3600000
variable {S : ℕ → ℕ} {m n d r a w : ℕ}

theorem ap_cubic (g : Increasing S m n) (rp : r < d) (a w : ℕ) :
    w^3 ≤ (2*a+w)*(defects S m d r a w+1) *
      max (2240*d*w) (3200*d^2*(collisions S m).card) := by
  by_cases z : w = 0
  · simp [z]
  have wp : 0 < w := by omega
  let Q := 2*a/w+1
  let H := defects S m d r a w+1
  let X := max (2240*d*w) (3200*d^2*(collisions S m).card)
  have qp : 1 ≤ Q := Nat.succ_pos _
  have reach : 2*a ≤ Q*w :=
    ((Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self _)).le
  have cap : Q*w ≤ 2*a+w := by
    unfold Q
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have joint : w*w ≤ Q*H*X := by
    by_cases big : 2240*d*Q*H ≤ w
    · exact (ap_many g rp qp reach big).trans (by
        change 3200*d^2*Q*H*(collisions S m).card ≤ _
        calc
          _ = Q*H*(3200*d^2*(collisions S m).card) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _))
    · calc
        _ ≤ (2240*d*Q*H)*w := Nat.mul_le_mul_right w (by omega)
        _ = Q*H*(2240*d*w) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
  calc
    w^3 = (w*w)*w := by rw [Nat.pow_succ,Nat.pow_two]
    _ ≤ Q*H*X*w := Nat.mul_le_mul_right w joint
    _ = Q*w*H*X := by ac_rfl
    _ ≤ (2*a+w)*H*X := Nat.mul_le_mul_right X (Nat.mul_le_mul_right H cap)

theorem ap_cubic_few (g : Increasing S m n) (rp : r < d) (inside : d*(a+w) ≤ n)
    (few : 2*(collisions S m).card ≤ m+1) :
    w^3 ≤ 6400*d*n*n*(defects S m d r a w+1) := by
  have dp : 0 < d := by omega
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have x := termLower g (i:=m-1) (by omega)
    have y := g.cap (m-1) (by omega)
    omega
  have span : d*(2*a+w) ≤ 2*n := by
    rw [Nat.mul_add, Nat.mul_left_comm d 2]
    rw [Nat.mul_add] at inside
    omega
  have dw : d*w ≤ n := (Nat.mul_le_mul_left d (Nat.le_add_left _ _)).trans inside
  by_cases z : n = 0
  · have := Nat.le_mul_of_pos_left w dp
    simp [show w=0 by omega]
  have mx : max (2240*d*w) (3200*d^2*(collisions S m).card) ≤ 3200*d^2*n := by
    apply max_le
    · have large := Nat.le_mul_of_pos_left n (Nat.pow_pos (n:=2) dp)
      rw [Nat.mul_assoc,Nat.mul_assoc 3200]
      omega
    · exact Nat.mul_le_mul_left _ (by omega)
  let H := defects S m d r a w+1
  apply Nat.le_of_mul_le_mul_left _ dp
  calc
    _ ≤ d*((2*a+w)*H*max (2240*d*w) (3200*d^2*(collisions S m).card)) :=
      Nat.mul_le_mul_left _ (ap_cubic g rp a w)
    _ = (d*(2*a+w))*H*max (2240*d*w) (3200*d^2*(collisions S m).card) := by ac_rfl
    _ ≤ (2*n)*H*(3200*d^2*n) := Nat.mul_le_mul (Nat.mul_le_mul_right H span) mx
    _ = d*(6400*d*n*n*H) := by rw [Nat.pow_two, show 6400=2*3200 by decide]; ac_rfl

theorem ap_defect_half (g : Increasing S m n) (rp : r < d) (inside : d*(a+w) ≤ n)
    (dense : 6400*d*n*n*(defects S m d r a w+1) < w^3) :
    m+1 < 2*(collisions S m).card := by
  by_contra! few
  exact Nat.not_lt_of_ge (ap_cubic_few g rp inside few) dense

#print axioms ap_cubic
#print axioms ap_cubic_few
#print axioms ap_defect_half
end Credit357
