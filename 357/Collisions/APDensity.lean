import APMatches
import CellArithmetic

/-! A quadratic collision estimate divided by the number of defects
plus one. The offset can be comparable to the largest term. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3200000
variable {S : ℕ → ℕ} {m n d r a w Q : ℕ}

noncomputable def defects (S : ℕ → ℕ) (m d r a w : ℕ) :=
  (cellHoles (cleanCell S m d r) a (a+w)).card

lemma ap_count (g : Increasing S m n) (rp : r < d) (qp : 1 ≤ Q) (a w k : ℕ) :
    (a+w)/oddLen d (Q+1) ≤ a/oddLen d Q + (cellMultiplier S m d Q k).card
      + 24*(k+1)*(defects S m d r a w+1) := by
  have dp : 0 < d := by omega
  have u : shiftBy r Q ≤ shiftBy r (Q+1) := Nat.mul_le_mul_left _ (by omega)
  have v : shiftBy r (Q+1) < oddLen d (Q+1) := by
    unfold shiftBy oddLen
    have := Nat.mul_le_mul_right (Q+1) (show 2*r ≤ 2*d by omega)
    omega
  have h := cell_count (cleanCell S m d r) a (a+w) _ _ _ _ k
    (odd_pos _ _) (odd_order dp Q).le (odd_upper d qp) u v
  have t := ap_matches (r:=r) (a:=a) (b:=a+w) (k:=k) g dp qp
  unfold tests at t
  unfold defects
  omega

theorem ap_ratio (g : Increasing S m n) (rp : r < d) (qp : 1 ≤ Q)
    (reach : 2*a ≤ Q*w)
    (many : 448*oddLen d (Q+1)*(defects S m d r a w+1) ≤ w) :
    w*w ≤ 256*(oddLen d (Q+1))^2*(defects S m d r a w+1)*(ratioClass S m Q).card := by
  have dp : 0 < d := by omega
  have size : 2*(oddLen d (Q+1)-oddLen d Q)*a ≤ oddLen d Q*w := by
    rw [odd_next,Nat.add_sub_cancel_left]
    calc
      2*(2*d)*a = 2*d*(2*a) := by ac_rfl
      _ ≤ 2*d*(Q*w) := Nat.mul_le_mul_left _ reach
      _ ≤ oddLen d Q*w := by
        rw [← Nat.mul_assoc (2*d)]
        exact Nat.mul_le_mul_right w (Nat.le_succ _)
  exact cell_quadratic (fun k => (cellMultiplier S m d Q k).card)
    (odd_pos _ _) (odd_order dp Q).le size many (ap_count g rp qp a w)
    (cell_multipliers_le S m d Q)

theorem ap_many (g : Increasing S m n) (rp : r < d) (qp : 1 ≤ Q)
    (reach : 2*a ≤ Q*w)
    (many : 2240*d*Q*(defects S m d r a w+1) ≤ w) :
    w*w ≤ 3200*d^2*Q*(defects S m d r a w+1)*(collisions S m).card := by
  let H := defects S m d r a w+1
  have per (q : ℕ) (hq : q ∈ Ico Q (2*Q)) :
      w*w ≤ 256*(5*d*Q)^2*H*(ratioClass S m q).card := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq
    have p : oddLen d (q+1) ≤ 5*d*Q := by
      have t := Nat.mul_le_mul_left (2*d) (show q+1 ≤ 2*Q from hi)
      have v := Nat.mul_pos (show 0 < d by omega) qp
      rw [Nat.mul_assoc 2 d, Nat.mul_assoc 2 d, Nat.mul_left_comm d 2 Q] at t
      unfold oddLen
      rw [Nat.mul_assoc 5 d, Nat.mul_assoc 2 d]
      omega
    have h : 448*oddLen d (q+1)*H ≤ w := by
      apply le_trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 448 p))
      rw [← Nat.mul_assoc 448, ← Nat.mul_assoc 448]
      exact many
    have b := ap_ratio g rp (qp.trans lo) (reach.trans (Nat.mul_le_mul_right w lo)) h
    exact b.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left p 2))))
  have total := sum_le_sum per
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,
      show 2*Q-Q=Q by omega,← mul_sum] at total
  have bud := ratio_budget S m (Ico Q (2*Q))
  apply Nat.le_of_mul_le_mul_left _ qp
  rw [count_eq g,ordered]
  calc
    _ ≤ 256*(5*d*Q)^2*H*(pairs S m).card := total.trans (Nat.mul_le_mul_left _ bud)
    _ = Q*(3200*d^2*Q*H*(2*(pairs S m).card)) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_two d, Nat.pow_two Q,
        Nat.mul_assoc (5^2) (d*d), ← Nat.mul_assoc 256 (5^2), show 256*5^2 = 3200*2 by decide]
      ac_rfl

#print axioms ap_count
#print axioms ap_ratio
#print axioms ap_many
end Credit357
