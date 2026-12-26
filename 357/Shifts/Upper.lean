import Moment
open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 2500000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def mom (h : G → ℝ) (j : ℕ) := ∑ x, h x^(2*j)
def testP (h : G → ℝ) (K : ℝ) (j : ℕ) (x : G) :=
  (h x^(j+1) + 2*K * h x^j)^2

lemma poly (x a : ℝ) (j : ℕ) :
    x*(x^(j+1)+a*x^j)^2 =
      x^(2*(j+1)+1)+2*a*x^(2*(j+1))+a^2*x^(2*j+1) := by
  simp only [mul_add, mul_one, pow_add, pow_one, pow_mul]
  ring

lemma polyUpper (x a : ℝ) (j : ℕ) :
    (x^(j+1)+a*x^j)^2 ≤ 2*x^(2*(j+1))+2*a^2*x^(2*j) := by
  rw [mul_comm 2 (j+1),mul_comm 2 j,pow_mul,pow_mul]
  linarith only [sq_nonneg (x^(j+1)-a*x^j)]

theorem moment_step {h : G → ℝ} {K R : ℝ} (kp : 1 ≤ K) (rp : 0 ≤ R)
    (j : ℕ) (odd : ∀ l : ℕ, 0 ≤ ∑ x, h x^(2*l+1))
    (test : (∑ x, h x * testP h K j x) ≤ K*(∑ x, testP h K j x) + R) :
    mom h (j+1) ≤ 4*K^2*mom h j + R := by
  have low : 4*K*mom h (j+1) ≤ ∑ x, h x * testP h K j x := by
    simp only [testP,poly,sum_add_distrib, ← mul_sum, mom]
    linarith only [odd (j+1),mul_nonneg (sq_nonneg (2*K)) (odd j)]
  have up : (∑ x, testP h K j x) ≤ 2*mom h (j+1)+2*(2*K)^2*mom h j := by
    unfold mom
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => polyUpper _ _ _
  have nn : 0 ≤ K := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*K by linarith)
  linarith only [low,test,mul_le_mul_of_nonneg_left up nn,
    mul_le_mul_of_nonneg_right kp rp,rp]

theorem bound_moment {h : G → ℝ} {K R : ℝ} (kp : 1 ≤ K) (rp : 0 ≤ R)
    (k : ℕ) (odd : ∀ l : ℕ, 0 ≤ ∑ x, h x^(2*l+1))
    (test : ∀ j < k, (∑ x, h x * testP h K j x) ≤ K*(∑ x, testP h K j x) + R) :
    mom h k ≤ (4*K^2)^k * ((N:ℝ)+k*R) := by
  have le : 1 ≤ 4*K^2 := by nlinarith
  induction k with
  | zero => simp [mom,ZMod.card]
  | succ k ih =>
    have st := moment_step kp rp k odd (test k (by omega))
    have prev := ih (fun j hj => test j (by omega))
    have q := one_le_pow₀ le (n:=k+1)
    rw [Nat.cast_succ]
    have c := mul_le_mul_of_nonneg_right q rp
    rw [pow_succ] at c ⊢
    linarith only [st,c,mul_le_mul_of_nonneg_left prev (by linarith : 0 ≤ 4*K^2)]

omit [NeZero N] in
lemma origin_bound {h : G → ℝ} {K : ℝ} (kp : 1 ≤ K) (hp : 0 ≤ h 0)
    {j k : ℕ} (lt : j < k) : testP h K j 0 ≤ (h 0+2*K)^(2*k) := by
  have e : 1 ≤ h 0+2*K := by linarith
  have kn : 0 ≤ K := by linarith
  rw [mul_comm 2 k,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ',← add_mul]
  calc
    _ ≤ (h 0+2*K)*(h 0+2*K)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) j) (by linarith)
    _ = (h 0+2*K)^(j+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ e lt

#print axioms bound_moment
end Echo357
