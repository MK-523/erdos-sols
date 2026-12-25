import DenseScale

/-! # Bounds for the auxiliary, large, small, and smooth prime exceptions -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 1800000

variable {t b x : ℕ} {s : Scale t}

def Budget (t x : ℕ) (A : Finset ℕ) (k : ℕ := 1) := t * A.card ≤ k*x

theorem Budget.join {A B : Finset ℕ} {j k : ℕ}
    (h : Budget t x A j) (l : Budget t x B k) : Budget t x (A ∪ B) (j+k) := by
  unfold Budget
  apply (Nat.mul_le_mul_left t (card_union_le A B)).trans
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add h l

theorem paid_mul {u v : ℕ} (a : t*u ≤ v) (x : ℕ) : t*(u*(x/v)) ≤ x := by
  rw [←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ a).trans (Nat.mul_div_le x v)

theorem aux_loss {E : Finset ℕ} {u : ℕ} (p : 0 < u) (bound : t*E.card ≤ u)
    (start : ∀ e ∈ E, u ≤ e) (x : ℕ) : Budget t x (touched x E) := by
  unfold Budget
  rw [one_mul]
  exact (Nat.mul_le_mul_left _ (large_divisors x p start)).trans (paid_mul bound x)

theorem pay {A : Finset ℕ} {q : ℚ} (a : (A.card:ℚ) ≤ x*q)
    (small : (t:ℚ)*q ≤ 1) : Budget t x A := by
  unfold Budget
  rw [one_mul]
  have u : (t:ℚ)*A.card ≤ x := by
    apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans_eq (mul_one _)
  exact_mod_cast u

theorem band_count {n A : ℕ} (h : (t:ℚ)*mu (band A n) ≤ 1) :
    t*(band A n).card ≤ n := by
  have ub : ((band A n).card:ℚ) ≤ n * mu (band A n) := by
    rw [mu,mul_sum]
    calc
      _ = ∑ _p ∈ band A n, (1:ℚ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        rw [←mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr (band_prime hp).pos),one_mul]
        exact Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2
  simpa [Budget] using pay ub h

theorem Scale.At.top (h : s.At b x) : x ≤ b^(2*s.r+1) := by
  rw [pow_succ']
  exact h.right.trans (Nat.mul_le_mul_right _ h.base)

theorem Scale.At.pos (h : s.At b x) : 0 < b := lt_of_lt_of_le (by decide) h.base

def stripe (s : Scale t) (b : ℕ) := band (b^(s.r-s.c)) (b^(s.r+1))
def indices (s : Scale t) := Ico s.c (s.r-s.c)
def largeCollisions (s : Scale t) (b x : ℕ) :=
  collisions x (indices s) (primesAt b)
def overflowSet (x y : ℕ) := overflow x y (band 0 y)

theorem stripe_loss (h : s.At b x) : Budget t x (touched x (stripe s b)) := by
  have := s.bounds
  have := h.big
  apply pay (first_cost x (fun p hp => (band_prime hp).pos))
  have u := mass_upper (b:=b) (r:=s.r-s.c) (by omega) (by omega) (s.c+1)
  rw [show s.r-s.c+(s.c+1) = s.r+1 by omega] at u
  apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg t)).trans
  rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s.r-s.c)),one_mul]
  push_cast
  rw [add_assoc]
  exact_mod_cast s.trim

theorem bin_loss (h : s.At b x) : Budget t x (largeCollisions s b x) := by
  have := s.bounds
  have := h.big
  have u : ∑ i ∈ indices s, mu (primesAt b i)^2 ≤ (s.r:ℚ) * (5/(s.c:ℚ))^2 := by
    calc
      _ ≤ ∑ _i ∈ indices s, (5/(s.c:ℚ))^2 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨low,up⟩ := mem_Ico.mp hi
        have hu := mass_upper (b:=b) (r:=i) (by omega) (by omega) 1
        norm_num at hu
        exact pow_le_pow_left₀ (mu_nn _) (hu.trans (div_le_div_of_nonneg_left (by norm_num)
          (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr low))) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp [indices];omega))
          (sq_nonneg _)
  apply pay (collisions_bound x (indices s) (primesAt b) (fun i _ p hp => (band_prime hp).pos))
  apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by
    have : 0 < s.c := by omega
    positivity),one_mul]
  have bins : (25:ℚ)*t*s.r ≤ (s.c:ℚ)^2 := by exact_mod_cast s.bins
  linarith only [bins]

theorem overflow_loss (h : s.At b x) : Budget t x (overflowSet x (b^s.d)) := by
  have := s.tol
  have := s.floor
  have := s.bounds
  have := h.big
  have mass := mass_upper (b:=b) (r:=s.d-1) (by omega) (by omega) 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.d)] at mass
  have small : (t:ℚ)*mu (band (b^(s.d-1)) (b^s.d)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans
    rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s.d-1)),one_mul]
    norm_num
    exact_mod_cast (show t*5 ≤ s.d-1 by omega)
  have base : t*b^(s.d-1) ≤ b^s.d := by
    apply (Nat.mul_le_mul_right _ h.tol).trans
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s.d)]
  have card : t * (band 0 (b^s.d)).card ≤ 2*b^s.d+1 := by
    have sub : band 0 (b^s.d) ⊆ Icc 1 (b^(s.d-1)) ∪ band (b^(s.d-1)) (b^s.d) := by
      intro p hp
      by_cases le : p ≤ b^(s.d-1)
      · exact mem_union_left _ (mem_Icc.mpr ⟨(band_prime hp).pos,le⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge le,
          (mem_Ioc.mp (mem_filter.mp hp).1).2⟩,band_prime hp⟩)
    have u := Nat.mul_le_mul_left t ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.mul_add] at u
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at u
    have := band_count small
    omega
  unfold Budget overflowSet
  rw [one_mul]
  apply le_trans _ (paid_mul card x)
  exact Nat.mul_le_mul_left _ (SharpTail.overflow_loss x _ (Nat.pow_pos h.pos)
    (fun p hp => band_prime hp))

#print axioms bin_loss
#print axioms stripe_loss
#print axioms overflow_loss
end E1189.Dense
