import Offset
import RunSum

/-! Count distinct length pairs inside any interval of values. -/
namespace Credit357
open Finset
set_option maxHeartbeats 1600000
variable {S : ℕ → ℕ} {m n a w Q R : ℕ}

theorem offset_budget (g : Increasing S m n) (start : (Q*2^R)^2 ≤ a)
    (qp : 1 ≤ Q) (rp : 1 ≤ R) (reach : a ≤ Q*w) :
    R*w ≤ (collisions S m).card + 2*w +
      2*(Q*2^R)*(3*(vacancies S m a (a+w)).card+3) := by
  have b (q : ℕ) (lo : Q ≤ q) (hi : q < Q*2^R) :
      (a+w)/(q+1) ≤ a/q + (ofLength S m q).card +
        3*(vacancies S m a (a+w)).card + 2 := by
    rw [Nat.pow_two] at start
    exact offset_single g (by omega) ((Nat.mul_le_mul hi.le hi.le).trans start) _
  have h := run_sum (fun q => (ofLength S m q).card) qp rp reach b
  have k := length_budget S m (Ico Q (Q*2^R))
  rw [count_eq g,ordered]
  omega

theorem offset_half (g : Increasing S m n) (start : (Q*2^R)^2 ≤ a)
    (qp : 1 ≤ Q) (rp : 1 ≤ R) (reach : a ≤ Q*w)
    (wide : m+1+6*w < 2*(R*w))
    (few : 2*(Q*2^R)*(3*(vacancies S m a (a+w)).card+3) ≤ w) :
    m+1 < 2*(collisions S m).card := by
  have := offset_budget g start qp rp reach
  omega

#print axioms offset_budget
#print axioms offset_half
end Credit357
