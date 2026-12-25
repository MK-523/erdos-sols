import PureDef
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

def word (n X : ℕ) (g : ℕ → ℕ) := ∑ i ∈ range n, g i * X^i

theorem word_two {X : ℕ} (hx : 1 < X) (n : ℕ) :
    word n X (fun i => i*i) =
      (n*n*X^n - X * (2*rising X n + (X^n-1)/(X-1))) / (X-1) := by
  have E : word n X (fun i => i*i) * (X-1) +
      X * (2*word n X id + word n X (fun _ => 1)) = n*n*X^n := by
    unfold word
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,sum_range_succ,pow_succ]
      rw [Nat.add_mul _ _ (X-1),Nat.mul_sub (n*n*X^n), Nat.mul_one]
      simp only [id_eq,one_mul] at *
      have le := Nat.le_mul_of_pos_right (n*n*X^n) (by omega : 0 < X)
      have eq : (n+1)*(n+1)*(X^n*X) =
          (n*n*X^n)*X + X * (2*(n*X^n) + X^n) := by ring
      rw [eq,Nat.mul_add 2, add_add_add_comm, Nat.mul_add X]
      omega
  simp only [word,id_eq,one_mul] at E
  rw [rising_sum hx,geo_sum hx,word]
  symm
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

def Feature (g : ℕ → ℕ) : Prop := ∀ {n X : ℕ → ℕ},
    Arith n → Arith X → (∀ k, 1 < X k) → Arith (fun k => word (n k) (X k) g)

open Arith
theorem feature_one : Feature (fun _ => 1) := by
  intro n X hn hx h
  have E (k : ℕ) : word (n k) (X k) (fun _ => 1) = (X k^n k-1)/(X k-1) := by
    simp [word,geo_sum (h k)]
  simp_rw [E]
  exact ((hx.pow hn).sub (lit 1)).div (hx.sub (lit 1))

theorem feature_id : Feature (fun i => i) := by
  intro n X hn hx h
  have E (k : ℕ) : word (n k) (X k) (fun i => i) = rising (X k) (n k) := (rising_sum (h k)).symm
  simp_rw [E]
  unfold rising
  exact ((hn.mul (hx.pow hn)).sub (hx.mul
    (((hx.pow hn).sub (lit 1)).div (hx.sub (lit 1))))).div (hx.sub (lit 1))

theorem feature_sq : Feature (fun i => i*i) := by
  intro n X hn hx h
  have T := feature_id hn hx h
  have S := feature_one hn hx h
  have E (k : ℕ) := word_two (h k) (n k)
  simp_rw [E,fun k => rising_sum (h k),fun k => geo_sum (h k)]
  simp only [word,one_mul] at T S
  exact (((hn.mul hn).mul (hx.pow hn)).sub (hx.mul (((lit 2).mul T).add S))).div (hx.sub (lit 1))

theorem feature_pow (c : ℕ) (hc : 0 < c) : Feature (fun i => c^i) := by
  intro n X hn hx h
  have H (k : ℕ) : 1 < c * X k := (h k).trans_le (Nat.le_mul_of_pos_left _ hc)
  have T := feature_one hn ((lit c).mul hx) H
  simpa only [word,one_mul,mul_pow] using T

theorem word_scale (n X b : ℕ) (g : ℕ → ℕ) :
    word n X (fun i => b*g i) = b*word n X g := by
  simp only [word,mul_sum,mul_assoc]

theorem word_add (n X : ℕ) (f g : ℕ → ℕ) :
    word n X (fun i => f i + g i) = word n X f + word n X g := by
  simp only [word,add_mul,sum_add_distrib]

end E1189.Pure
