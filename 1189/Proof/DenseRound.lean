import DenseSupport
import BaseDensePartition

/-! # Feasibility after replacing every medium prime by its group cap -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2200000
variable {t b x n m K : ℕ} {s : Scale t} {E : Finset ℕ}

theorem shrink (h : m ≤ K) : (K-m)*(K+1)^m ≤ K^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have f : (K-(m+1))*(K+1) ≤ (K-m)*K := by
      rw [Nat.mul_succ,show K-m = K-(m+1)+1 by omega,Nat.succ_mul]
      omega
    rw [pow_succ' (K+1),←mul_assoc,pow_succ' K (m+1)]
    apply (Nat.mul_le_mul_right _ f).trans
    rw [mul_comm (K-m),mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (by omega))

theorem room (ht : 2 ≤ t) (hp : 0 < K) (h : t*m ≤ K) :
    (K+1)^m * (t-1) ≤ K^m*t := by
  have mle := (Nat.le_mul_of_pos_left m (by omega : 0 < t)).trans h
  have z : K*(t-1) ≤ (K-m)*t := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.mul_comm m]
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_comm _ (t-1),←mul_assoc,←mul_assoc,←pow_succ']
  apply (Nat.mul_le_mul_right _ z).trans
  rw [mul_comm _ t,mul_assoc,mul_comm _ t]
  exact Nat.mul_le_mul_left t (shrink mle)

theorem inflate {Q : Finset ℕ} {u : ℕ → ℕ} {z y : ℕ} (ht : 2 ≤ t) (kp : 0 < K)
    (h : t*Q.card ≤ K) (hn : n ≤ (t-1)*x/t)
    (eq : n = z*(∏ q ∈ Q,q)*y)
    (bound : ∀ q ∈ Q, K*u q ≤ (K+1)*q) :
    z*(∏ q ∈ Q, u q)*y ≤ x := by
  have rate : K^Q.card * (∏ q ∈ Q, u q) ≤ (K+1)^Q.card * ∏ q ∈ Q,q := by
    rw [←prod_const,←prod_const,←prod_mul_distrib,←prod_mul_distrib]
    exact prod_le_prod' bound
  have pay : n*t ≤ (t-1)*x := (Nat.le_div_iff_mul_le (by omega : 0<t)).mp hn
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < K^Q.card from Nat.pow_pos kp) (by omega : 0<t))
  calc
    _ = (K^Q.card * (∏ q ∈ Q,u q)) * (z*y*t) := by ring
    _ ≤ ((K+1)^Q.card * ∏ q ∈ Q,q) * (z*y*t) := Nat.mul_le_mul_right _ rate
    _ = (K+1)^Q.card * (n*t) := by rw [eq]; ring
    _ ≤ (K+1)^Q.card * ((t-1)*x) := Nat.mul_le_mul_left _ pay
    _ ≤ K^Q.card * t * x := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (room ht kp h)

def K₀ (s : Scale t) := t * (2*s.r+4)
abbrev Partition (s : Scale t) (b x : ℕ) := Medium b s.d s.c (K₀ s) t x

theorem partition (_h : s.At b x) (hu : 4*K₀ s ≤ b) : Nonempty (Partition s b x) := by
  have := s.bounds
  exact medium_exists (by omega) (by omega) s.tol (Nat.mul_le_mul_left _ (by omega)) hu
#print axioms inflate
end E1189.Dense
