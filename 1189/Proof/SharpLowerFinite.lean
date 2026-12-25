import SharpLowerPower

namespace E1189.FactorialSieve
open Finset SharpPool
set_option maxHeartbeats 2200000

def smoothThreshold (r : ℕ) :=
  max (max r 26) (max (threshold r (2*r+1)) (threshold 3 (2*r+1)))

theorem pool_squeeze {r x : ℕ} (hr : 2 ≤ r) (hx : smoothThreshold r ≤ x) :
    (1 - harmonicBlock r - 13 / (r:ℚ)) * x ≤ ((pool x).card : ℚ) ∧
    ((pool x).card : ℚ) ≤ (1 - harmonicBlock r + 9 / (r:ℚ)) * x := by
  let s := 2*r+1
  have rs : r ≤ s := by unfold s; omega
  have e : 2*r + 1 ≤ s := le_rfl
  have hs : 2 ≤ s := by omega
  unfold smoothThreshold at hx
  have h : threshold r s ≤ x := by unfold s;omega
  have hp : threshold 3 s ≤ x := by unfold s;omega
  have high := sieve_upper hr e h
  have low := sieve (by omega : 1 ≤ r) hs ((le_max_right _ _).trans h)
  have err := loss_estimate hs hp
  let P := ∑ p ∈ largePrimes x, x / p
  have loss : (s:ℚ) * (lost x:ℚ) ≤ (s:ℚ) * P + 6 * (x:ℚ) := by exact_mod_cast err
  have ps : (0:ℚ) < s := Nat.cast_pos.mpr (by omega)
  have pr : (0:ℚ) < r := Nat.cast_pos.mpr (by omega)
  have sx : (r:ℚ) ≤ s := by exact_mod_cast rs
  have px : (r:ℚ) ≤ x := by exact_mod_cast (show r ≤ x by omega)
  have ex : (x:ℚ) / r ≥ 1 := (le_div_iff₀ pr).mpr (by simpa using px)
  have six : (6:ℚ) / (r+1) * x ≤ 6 / (r:ℚ) * x :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) pr
      (by linarith)) (Nat.cast_nonneg _)
  have lower : harmonicBlock r * x - 9/(r:ℚ) * x ≤ P := by
    rw [sub_le_iff_le_add',div_mul_eq_mul_div]
    have key : harmonicBlock r * x - P ≤ 9 * (x:ℚ)/s := by
      apply (le_div_iff₀ ps).mpr
      unfold P
      linarith only [low]
    have tr := key.trans (div_le_div_of_nonneg_left (by positivity) pr sx)
    linarith only [tr]
  have top : (lost x:ℚ) ≤ P + 6/(r:ℚ) * x := by
    rw [div_mul_eq_mul_div]
    have key : (lost x:ℚ) - P ≤ 6 * (x:ℚ)/s := by
      apply (le_div_iff₀ ps).mpr
      linarith only [loss]
    have tr := key.trans (div_le_div_of_nonneg_left (by positivity) pr sx)
    linarith only [tr]
  have cnt : ((pool x).card:ℚ)+1+lost x = (x:ℚ) := by
    exact_mod_cast card_exact (x:=x) (by omega)
  have cnt' : ((pool x).card:ℚ)+1+P ≤ (x:ℚ) := by
    exact_mod_cast pool_size_bound (x:=x) (by omega)
  constructor
  · change (P:ℚ) ≤ _ at high
    simp only [div_eq_mul_inv] at ex six top high ⊢
    linarith only [ex,six,top,high,cnt]
  · linarith only [lower,cnt']

#print axioms pool_squeeze
end E1189.FactorialSieve
