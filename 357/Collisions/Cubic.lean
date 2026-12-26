import HighInterval

/-! Every interval, without a hypothesis on its location or occupancy.
A small collision count implies a quantitative lower bound on omissions. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3600000
variable {S : ℕ → ℕ} {m n a w : ℕ}

theorem cubic (g : Increasing S m n) (a w : ℕ) :
    w^3 ≤ (2*a+w)*((vacancies S m a (a+w)).card+1) *
      max (448*w) (256*(collisions S m).card) := by
  by_cases z : w = 0
  · simp [z]
  have wp : 0 < w := by omega
  let Q := 2*a/w+1
  let H := (vacancies S m a (a+w)).card+1
  let X := max (448*w) (256*(collisions S m).card)
  have qp : 1 ≤ Q := Nat.succ_pos _
  have reach : 2*a ≤ Q*w :=
    ((Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self _)).le
  have cap : Q*w ≤ 2*a+w := by
    unfold Q
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have joint : w*w ≤ Q*H*X := by
    by_cases big : 448*Q*H ≤ w
    · exact (interval_many g qp reach big).trans (by
        change 256*Q*H*(collisions S m).card ≤ _
        calc
          _ = Q*H*(256*(collisions S m).card) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _))
    · calc
        _ ≤ (448*Q*H)*w := Nat.mul_le_mul_right w (by omega)
        _ = Q*H*(448*w) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
  calc
    w^3 = (w*w)*w := by rw [Nat.pow_succ,Nat.pow_two]
    _ ≤ Q*H*X*w := Nat.mul_le_mul_right w joint
    _ = Q*w*H*X := by ac_rfl
    _ ≤ (2*a+w)*H*X := Nat.mul_le_mul_right X (Nat.mul_le_mul_right H cap)

theorem cubic_few (g : Increasing S m n) (inside : a+w ≤ n)
    (few : 2*(collisions S m).card ≤ m+1) :
    w^3 ≤ 896*n*n*((vacancies S m a (a+w)).card+1) := by
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have x := termLower g (i:=m-1) (by omega)
    have y := g.cap (m-1) (by omega)
    omega
  by_cases z : n = 0
  · simp [show w=0 by omega]
  let H := (vacancies S m a (a+w)).card+1
  refine (cubic g a w).trans ?_
  calc
    _ ≤ (2*n)*H*(448*n) := Nat.mul_le_mul (Nat.mul_le_mul_right H (by omega)) (by omega)
    _ = 896*n*n*H := by rw [show 896=2*448 by decide]; ac_rfl

theorem dense_patch_half (g : Increasing S m n) (inside : a+w ≤ n)
    (dense : 896*n*n*((vacancies S m a (a+w)).card+1) < w^3) :
    m+1 < 2*(collisions S m).card := by
  by_contra! few
  exact Nat.not_lt_of_ge (cubic_few g inside few) dense

#print axioms cubic
#print axioms cubic_few
#print axioms dense_patch_half
end Credit357
