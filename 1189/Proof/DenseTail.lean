import DenseLoss

/-! # Combining the eleven exceptional sets in the pool -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2000000
variable {t b x : ℕ} {s : Scale t}

def high (x b i j : ℕ) := (Icc 1 x).filter fun n => b^j ≤ smooth (b^i) n

theorem high_loss {i j : ℕ} (h : s.At b x) (hj : 0 < j) (cost : 3*t*i ≤ j) :
    Budget t x (high x b i j) := by
  unfold Budget
  rw [one_mul]
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left t (high_tail x i j h.base)).trans
  rw [show t*(3*x*i) = 3*t*i*x by ring]
  exact Nat.mul_le_mul_right _ cost

theorem low_loss (h : s.At b x) :
    Budget t x (small x (b^(2*s.β)) (b^s.c)) := by
  have := s.bounds
  have hb := h.threshold.trans (Nat.le_self_pow (by omega : 2*s.β ≠ 0) _)
  have hy : (b^(2*s.β))^(2^(12*t)) ≤ b^s.c := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right h.pos s.gap
  have hx := (Nat.pow_le_pow_right h.pos (by omega : s.c ≤ 2*s.r)).trans h.left
  have u := small_count hb hy x
  rw [Nat.mul_assoc] at u
  unfold Budget
  omega

def upper (x t : ℕ) := Ioc ((t-1)*x/t) x

theorem upper_loss (h : s.At b x) : Budget t x (upper x t) 2 := by
  have := s.bounds
  have ht := s.tol
  have tx := h.tol.trans ((Nat.le_self_pow (by omega : 2*s.r ≠ 0) b).trans h.left)
  have m := Nat.lt_mul_div_succ ((t-1)*x) (by omega : 0 < t)
  rw [Nat.mul_succ] at m
  have z : (t-1)*x = t*x-x := by rw [Nat.sub_mul,one_mul]
  unfold Budget upper
  rw [Nat.card_Ioc,Nat.mul_sub]
  omega

def bad (s : Scale t) (b x : ℕ) (E M : Finset ℕ) :=
  touched x (stripe s b) ∪ largeCollisions s b x ∪ squares x (b^s.d) ∪
    touched x E ∪ overflowSet x (b^s.d) ∪ M ∪
    small x (b^(2*s.β)) (b^s.c) ∪ high x b s.c s.B ∪ high x b s.d s.a ∪
    high x b (5*s.B) (2*s.r-1) ∪ range (b^(2*s.r-1)) ∪ upper x t

def kept (s : Scale t) (b x : ℕ) (E M : Finset ℕ) := pool x \ bad s b x E M

theorem combined_loss {E M : Finset ℕ} (h : s.At b x)
    (aux : Budget t x (touched x E)) (med : Budget t x M) :
    Budget t x (bad s b x E M) 13 := by
  have := s.bounds
  have := s.tol
  have h₁ := (stripe_loss h).join (bin_loss h)
  have sq : Budget t x (squares x (b^s.d)) := by
    unfold Budget
    rw [one_mul]
    have sz := h.tol.trans (Nat.le_self_pow (by omega : s.d ≠ 0) _)
    apply (Nat.mul_le_mul_left _ (square_loss x (by omega : 1 ≤ b^s.d))).trans
    exact (Nat.mul_le_mul_right _ sz).trans (Nat.mul_div_le x _)
  have h₂ := ((((h₁.join sq).join aux).join (overflow_loss h)).join med).join (low_loss h)
  have h₃ := (h₂.join (high_loss h (by omega) s.level)).join (high_loss h (by omega) s.little)
  have edge : 3*t*(5*s.B) ≤ 2*s.r-1 := by
    rw [show 3*t*(5*s.B) = 15*t*s.B by ring]
    have := s.large
    omega
  have h₄ := h₃.join (high_loss h (by omega) edge)
  have start : Budget t x (range (b^(2*s.r-1))) := by
    unfold Budget
    rw [one_mul,card_range]
    apply (Nat.mul_le_mul_right _ h.tol).trans
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*s.r)]
    exact h.left
  exact (h₄.join start).join (upper_loss h)

theorem kept_size {E M : Finset ℕ} (h : s.At b x)
    (aux : Budget t x (touched x E)) (med : Budget t x M) :
    t*(pool x).card ≤ t*(kept s b x E M).card + 13*x := by
  have lim := combined_loss h aux med
  have m : (pool x).card ≤ (kept s b x E M).card + (bad s b x E M).card :=
    card_le_card_sdiff_add_card
  apply (Nat.mul_le_mul_left t m).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left lim _
#print axioms kept_size
end E1189.Dense
