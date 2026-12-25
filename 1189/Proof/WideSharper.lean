import WidePrimes

/-!
The factorial sieve can be run with an arbitrarily large parameter.
Keeping the prime bands separate gives a sharper numerical constant.
-/
namespace E1189.Wide
open Finset Construct Construct.Data Chain FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
variable {u r w k s : ℕ}

theorem exact_band_mass (h : Huge u) {s : ℕ} (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) (lo : 1 ≤ r) (hi : r ≤ 1192) :
    999999 * u^(r+1) ≤ 1000000 * (r+1) * ∑ p ∈ band u r, (u^(r+1))/p := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have hb := h.big
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h.pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=s)
    (by omega) lo (by decide) lo (by omega) su rfl (by omega) yl
  have incl : (n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ u^(r+1))) ⊆
      band u r := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    rw [root] at hp
    exact mem_band.mpr ⟨Nat.prime_of_mem_primeFactors hm,hp,hp'⟩
  have z : (∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ u^(r+1),
      depth u r p * (u^(r+1)/p)) ≤ (r+1) * ∑ p ∈ band u r, (u^(r+1)/p) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset incl)
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,lim⟩ := mem_band.mp (incl hp)
    apply Nat.mul_le_mul_right
    exact (depth_le_iff r _ (by omega) pr.one_lt).mpr lim
  rw [Nat.mul_one] at pp
  have err := Nat.mul_le_mul_right (u^(r+1)) (show 1000000*(8*r) ≤ s by omega)
  have pay := pp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s z) _)
  have cost := Nat.mul_le_mul_left 1000000 pay
  rw [Nat.mul_add, ← Nat.mul_assoc 1000000 (8*r), Nat.mul_left_comm 1000000 s,
      Nat.mul_left_comm 1000000 s] at cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
  rw [Nat.mul_assoc 1000000, Nat.mul_left_comm s 999999, Nat.mul_left_comm s 1000000]
  rw [Nat.mul_left_comm s 1000000, Nat.mul_left_comm s 1000000] at cost
  omega

theorem exact_slots (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 1 ≤ r) (hi : r ≤ 1192) :
    999999 * u^1200 ≤ 1000000 * (r+1) * ∑ p ∈ band u r, u^1200/p := by
  let v := u^(1200-(r+1))
  have eq : v * u^(r+1) = u^1200 := by
    unfold v
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have m := Nat.mul_le_mul_left v (exact_band_mass h hs su lo hi)
  rw [Nat.mul_left_comm v, eq, Nat.mul_left_comm v, mul_sum _ _ v] at m
  apply m.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro p hp
  apply (Nat.le_div_iff_mul_le (mem_band.mp hp).1.pos).mpr
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)).trans eq.le

theorem exact_cap (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 1 ≤ r) (hi : r ≤ 1192) :
    999998 * u^1200 ≤ 2000000 * (r+1) * ∑ p ∈ band u r, cap u p := by
  have cond : 999999 * (∑ p ∈ band u r, u^1200/p) ≤ 2000000 * ∑ p ∈ band u r, cap u p := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,hu⟩ := mem_band.mp hp
    have ub := hu.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 1193 by omega))
    have enough : 10^12 ≤ u^1200/p := (Nat.le_div_iff_mul_le pr.pos).mpr
      ((Nat.mul_le_mul_left _ ub).trans (Bigger h (by decide)))
    unfold cap
    omega
  have pay := Nat.mul_le_mul_left 999999 (exact_slots h hs su lo hi)
  rw [Nat.mul_left_comm 999999 (1000000*(r+1))] at pay
  have cost := pay.trans (Nat.mul_le_mul_left _ cond)
  rw [Nat.mul_assoc 1000000, Nat.mul_left_comm (r+1) 2000000] at cost
  rw [Nat.mul_assoc 2000000]
  omega


#print axioms exact_cap
end E1189.Wide
