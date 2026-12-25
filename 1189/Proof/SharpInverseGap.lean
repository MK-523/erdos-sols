import SharpProfileGrowth
import SharpProfileInverse
import SharpShortWindow
import SharpSmallMeanProfile

noncomputable section
namespace E1189.SharpPool
open Finset Filter Topology
set_option maxHeartbeats 2000000
variable {x y k : ℕ}

def shift (k : ℕ) := poolInv k - primeInv k

theorem smooth_exact (hx : 12 ≤ x) :
    profile x = (pool x).card + 1 + excess x := by
  have ac := accounting x
  have card := card_exact hx
  have comp := pool_size_bound (x:=x) (by omega)
  unfold toll at ac
  unfold excess
  omega

theorem lower_shift (hk : 12 ≤ k)
    (hs : 4*(poolInv k).sqrt + 4 ≤ excess (poolInv k)) :
    excess (poolInv k) ≤ 4 * shift k := by
  have ⟨p,q,_⟩ := inv_order (k:=k) (by omega)
  have m : profile (primeInv k - 1) < k := by
    by_contra! ge
    have le : primeInv k ≤ primeInv k - 1 := (prime_spec (k:=k) (by omega)).2 ge
    omega
  have l : k ≤ (pool (poolInv k)).card := (pool_inv_spec (k:=k) (by omega)).1
  have e := profile_growth (show primeInv k - 1 ≤ poolInv k by omega)
  have eq := smooth_exact (x:=poolInv k) (by omega)
  unfold shift
  omega

theorem linear_ceil :
    ∀ᶠ k : ℕ in atTop, leastModulus k ≤ 10*k := by
  obtain ⟨K,hK⟩ := Ten.simultaneous
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have := (hK k hk).minimum
  omega

theorem cube_bookkeeping {d a b : ℕ} (pos : 0 < x)
    (bd : d ≤ 1+3600*a+400*b) (ab : a^3 ≤ 8*x^2) (bb : b^3 ≤ x^2) (ub : x ≤ 10*k) :
    d^3 ≤ 10^16 * k^2 := by
  let v := max 1 (max a b)
  have sz : v^3 ≤ 8*x^2 := by
    have xp : 0 < x^2 := Nat.pow_pos pos
    unfold v
    rcases le_total a b with le|le
    · rw [max_eq_right le]
      rcases le_total 1 b with le|le
      · rw [max_eq_right le]; omega
      rw [max_eq_left le,one_pow]; omega
    rw [max_eq_left le]
    rcases le_total 1 a with le|le
    · rw [max_eq_right le]; exact ab
    rw [max_eq_left le,one_pow]; omega
  have u : d ≤ 4001*v := by unfold v; omega
  apply (Nat.pow_le_pow_left u 3).trans
  rw [mul_pow]
  have c := Nat.pow_le_pow_left ub 2
  rw [mul_pow] at c
  norm_num at c ⊢
  omega

theorem upper_shift :
    ∀ᶠ k : ℕ in atTop, (shift k)^3 ≤ 10^16 * k^2 := by
  obtain ⟨N,hN⟩ := SharpTail.one_band
  filter_upwards [linear_ceil,eventually_ge_atTop (N+64^3+1)] with k bound large
  have hk : 5 ≤ k := by omega
  obtain ⟨p,q,u⟩ := inv_order hk
  let x := poolInv k - 1
  have hx : N ≤ x := by unfold x; omega
  have h : 64^3 ≤ x := by unfold x; omega
  by_cases ord : primeInv k ≤ x
  · obtain ⟨P,mass,band,card⟩ := hN x hx
    have gain := short_window band mass ord
    have below : (pool x).card < k := by
      by_contra! enough
      have le : poolInv k ≤ x := (pool_inv_spec hk).2 enough
      unfold x at le
      omega
    have start : k ≤ profile (primeInv k) := (prime_spec hk).1
    have eq := smooth_exact (x:=x) (by omega)
    have cap : (excess x)^3 ≤ 8*x^2 := tail_cube h
    have step : poolInv k = x + 1 := by unfold x; omega
    exact cube_bookkeeping (by omega : 0 < x) (by unfold shift; omega) cap card (by omega)
  have e : shift k = 0 := by unfold shift; unfold x at ord; omega
  simp [e]

#print axioms lower_shift
#print axioms upper_shift
end E1189.SharpPool
