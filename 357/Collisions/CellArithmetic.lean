import WideArithmetic

namespace Credit357
open Finset

/-- The cost of moving from denominator `q` to `p` is at most
`(a/q)*(p-q)`, which the width hypothesis bounds by half the width. -/
private lemma cell_trial {a w H q p k c : ℕ} (hq : 1 ≤ q) (ord : q ≤ p)
    (ha : 2*(p-q)*a ≤ q*w)
    (bound : (a+w)/p ≤ a/q + c + 12*(k+1)*(H+1)) :
    w ≤ 2*p*c + p*(H+1)*(24*k+26) := by
  have trunc := Nat.div_mul_le_self a q
  have half : 2*(a/q*(p-q)) ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = 2*(p-q)*(a/q*q) := by ac_rfl
      _ ≤ 2*(p-q)*a := Nat.mul_le_mul_left _ trunc
      _ ≤ q*w := ha
  have split : a/q*p = a/q*q + a/q*(p-q) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' ord]
  have top : a+w < (a/q + c + 12*(k+1)*(H+1) + 1)*p :=
    (Nat.div_lt_iff_lt_mul (hq.trans ord)).mp (Nat.lt_succ_of_le bound)
  have err : 12*(k+1)*(H+1)*p = 12*(p*(H+1))*(k+1) := by ac_rfl
  have one : p ≤ p*(H+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, split, Nat.mul_comm c,
    err, Nat.mul_succ (12*(p*(H+1))), Nat.mul_assoc 12] at top
  rw [Nat.mul_assoc 2, Nat.mul_add, Nat.mul_left_comm _ 24, Nat.mul_comm _ 26]
  omega

private lemma cell_sum {a w H q p : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q) (ord : q ≤ p)
    (ha : 2*(p-q)*a ≤ q*w)
    (bound : ∀ k : ℕ, (a+w)/p ≤ a/q + C k + 12*(k+1)*(H+1)) (h : ℕ) :
    h*w ≤ 2*p*(∑ k ∈ range h, C k) + p*(H+1)*h*(12*h+14) := by
  induction h with
  | zero => simp
  | succ j ih =>
    have step := cell_trial hq ord ha (bound j)
    have tri : (j+1)*(12*(j+1)+14) = j*(12*j+14) + (24*j+26) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [Nat.succ_mul, sum_range_succ, Nat.mul_add (2*p),
      Nat.mul_assoc (p*(H+1)), tri, Nat.mul_add (p*(H+1)),
      ← Nat.mul_assoc (p*(H+1)) j]
    omega

/-- Quadratic bound for two ordered positive denominators. -/
theorem cell_quadratic {a w H q p T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q) (ord : q ≤ p)
    (ha : 2*(p-q)*a ≤ q*w) (large : 448*p*(H+1) ≤ w)
    (bound : ∀ k : ℕ, (a+w)/p ≤ a/q + C k + 24*(k+1)*(H+1))
    (budget : ∀ h : ℕ, (∑ k ∈ range h, C k) ≤ T) :
    w*w ≤ 256*p^2*(H+1)*T := by
  let E := 2*H+1
  have eq : E+1 = 2*(H+1) := by dsimp [E]; omega
  have denom : p-1+1 = p := by omega
  have size : 224*(p-1+1)*(E+1) ≤ w := by
    rw [denom, eq]
    calc
      _ = 448*p*(H+1) := by
        rw [show (448 : ℕ) = 224*2 from rfl]
        ac_rfl
      _ ≤ w := large
  have step (k : ℕ) : (a+w)/p ≤ a/q + C k + 12*(k+1)*(E+1) := by
    have fact : 12*(k+1)*(E+1) = 24*(k+1)*(H+1) := by
      rw [eq, show (24 : ℕ) = 12*2 from rfl]
      ac_rfl
    rw [fact]
    exact bound k
  have cost (h : ℕ) :
      h*w ≤ 2*(p-1+1)*T + (p-1+1)*(E+1)*h*(12*h+14) := by
    rw [denom]
    exact (cell_sum C hq ord ha step h).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (budget h)) _)
  have result := wide_optimize size rfl (cost (w/(24*((p-1+1)*(E+1)))))
  rw [denom, eq] at result
  calc
    _ ≤ 128*p^2*(2*(H+1))*T := result
    _ = _ := by
      rw [show (256 : ℕ) = 128*2 from rfl]
      ac_rfl

/-- A single bound covering small widths as well as the quadratic regime. -/
theorem cell_rough {a w H q p T : ℕ} (C : ℕ → ℕ) (hq : 1 ≤ q) (ord : q ≤ p)
    (ha : 2*(p-q)*a ≤ q*w)
    (bound : ∀ k : ℕ, (a+w)/p ≤ a/q + C k + 24*(k+1)*(H+1))
    (budget : ∀ h : ℕ, (∑ k ∈ range h, C k) ≤ T) :
    w*w ≤ p^2*(H+1)*max (448*w) (256*T) := by
  by_cases large : 448*p*(H+1) ≤ w
  · calc
      _ ≤ 256*p^2*(H+1)*T := cell_quadratic C hq ord ha large bound budget
      _ = p^2*(H+1)*(256*T) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)
  · have psq : p ≤ p^2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_left _ (hq.trans ord)
    calc
      w*w ≤ 448*p*(H+1)*w := Nat.mul_le_mul_right _ (by omega)
      _ = p*(H+1)*(448*w) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ psq) (le_max_left _ _)

#print axioms cell_quadratic
#print axioms cell_rough
end Credit357
