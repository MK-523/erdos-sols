import Ratios
import WideArithmetic

/-! A quantitative collision theorem for intervals away from the origin.
The estimate only counts missing integers in the interval being tested. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {S : ℕ → ℕ} {m n a w Q q : ℕ}

theorem ratio_many (g : Increasing S m n) (qp : 1 ≤ q) (reach : 2*a ≤ q*w)
    (wide : 224*(q+1)*((vacancies S m a (a+w)).card+1) ≤ w) :
    w*w ≤ 128*(q+1)^2*((vacancies S m a (a+w)).card+1)*(ratioClass S m q).card := by
  refine wide_quadratic (fun k => (multiplierClass S m q k).card) qp reach wide
    ?_ (multipliers_le S m q _)
  intro k _
  have x := wide_count S m a (a+w) q k qp
  have y := wide_le (a:=a) (b:=a+w) (k:=k) g qp
  unfold vacancies
  omega

theorem interval_many (g : Increasing S m n) (positive : 1 ≤ Q)
    (reach : 2*a ≤ Q*w)
    (wide : 448*Q*((vacancies S m a (a+w)).card+1) ≤ w) :
    w*w ≤ 256*Q*((vacancies S m a (a+w)).card+1)*(collisions S m).card := by
  let H := (vacancies S m a (a+w)).card+1
  have per (q : ℕ) (hq : q ∈ Ico Q (2*Q)) :
      w*w ≤ 128*(2*Q)^2*H*(ratioClass S m q).card := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq
    have h : 224*(q+1)*H ≤ w :=
      (Nat.mul_le_mul_right H (show 224*(q+1) ≤ 448*Q by omega)).trans wide
    have b := ratio_many g (positive.trans lo) (reach.trans (Nat.mul_le_mul_right w lo)) h
    have p := Nat.pow_le_pow_left (show q+1 ≤ 2*Q from hi) 2
    exact b.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 128 p)))
  have total := sum_le_sum per
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,
      show 2*Q-Q=Q by omega,← mul_sum] at total
  have bud := ratio_budget S m (Ico Q (2*Q))
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [count_eq g,ordered]
  calc
    _ ≤ 128*(2*Q)^2*H*(pairs S m).card := total.trans (Nat.mul_le_mul_left _ bud)
    _ = Q*(256*Q*H*(2*(pairs S m).card)) := by
      rw [Nat.pow_two, show 256 = 128*2 by decide]
      ac_rfl

#print axioms ratio_many
#print axioms interval_many
end Credit357
