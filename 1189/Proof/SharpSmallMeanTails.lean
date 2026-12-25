import SharpSmallMeanBand

/-! # Small and large smooth-part exceptions as integer inequalities -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 2000000
variable {b x y z t n : ℕ}

theorem mass_interval (hb : FactorialSieve.threshold 1 36 ≤ b) (hy : b^(2^t) ≤ y) :
    (t:ℚ)/4 ≤ mu (band b y) := by
  rw [mass_add (Nat.le_self_pow (by positivity : 2^t ≠ 0) b) hy]
  exact le_trans (dyadic_mass hb t) (le_add_of_nonneg_right (mu_nn _))

theorem small_count (hb : FactorialSieve.threshold 1 36 ≤ b)
    (hy : b^(2^t) ≤ y) (x : ℕ) :
    t * (small x b y).card ≤ 4*(x + 2*(y-b)) := by
  by_cases ht : t = 0
  · simp [ht]
  have pos : (0:ℚ) < t / 4 := by positivity
  have est := mass_interval hb hy
  have ne : (band b y).Nonempty := by
    by_contra hn
    have hi := pos.trans_le est
    simp [mu,not_nonempty_iff_eq_empty.mp hn] at hi
  have bound := (le_div_iff₀ (pos.trans_le est)).mp (smooth_loss x ne)
  have key := (mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (small x b y).card)).trans bound
  have out : (t:ℚ)*(small x b y).card ≤ 4*((x:ℚ)+2*(↑(y-b:ℕ):ℚ)) := by
    linarith only [key]
  exact_mod_cast out

theorem low_tail (hb : FactorialSieve.threshold 1 36 ≤ b)
    (hy : b^(2^t) ≤ y) (hx : y ≤ x) :
    t * ((Icc 1 x).filter (fun n => SmallMean.part y n ≤ b)).card ≤ 12*x := by
  have h := small_count hb hy x
  unfold small at h
  simp_rw [smooth_eq_part] at h
  omega

theorem high_tail (x i j : ℕ) (hb : 2 ≤ b) :
    j * ((Icc 1 x).filter (fun n => b^j ≤ smooth (b^i) n)).card ≤ 3*x*i := by
  simp_rw [smooth_eq_part]
  exact SmallMean.markov_integral x i j hb

/-- Simultaneous bounds on the two tails, in a common integral scale. -/
theorem both_tails {i j q : ℕ} (hb : 2 ≤ b)
    (cut : FactorialSieve.threshold 1 36 ≤ b^q)
    (gap : q * 2^t ≤ i) (top : b^i ≤ x) :
    t * j * ((Icc 1 x).filter (fun n =>
        smooth (b^i) n ≤ b^q ∨ b^j ≤ smooth (b^i) n)).card
      ≤ 12*x*j + 3*x*i*t := by
  let A := small x (b^q) (b^i)
  let B := (Icc 1 x).filter (fun n => b^j ≤ smooth (b^i) n)
  have eq : ((Icc 1 x).filter (fun n =>
      smooth (b^i) n ≤ b^q ∨ b^j ≤ smooth (b^i) n)) = A ∪ B := by
    ext n
    simp only [A,B,small,mem_filter,mem_union,and_or_left]
  have h : (b^q)^(2^t) ≤ b^i := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) gap
  have first : t*A.card ≤ 12*x := by
    change t*(small x (b^q) (b^i)).card ≤ 12*x
    have := small_count cut h x
    omega
  have last : j*B.card ≤ 3*x*i := high_tail x i j hb
  rw [eq]
  apply (Nat.mul_le_mul_left _ (card_union_le A B)).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ first
  · rw [Nat.mul_assoc,Nat.mul_comm t]
    exact Nat.mul_le_mul_right _ last

#print axioms low_tail
#print axioms high_tail
#print axioms both_tails
end E1189.SharpTail
