import SimpleInstance
import Certificate

/-! # Reciprocal sums over all disjoint prime bands used by the base -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain Chain.Digits
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r k n : ℕ}

open FactorialSieve

theorem band_weight (h : Huge u) (lo : 5 ≤ r) (hi : r ≤ 45) :
    4 * u^(r+1) ≤ 5 * r * ∑ p ∈ band u r, (u^(r+1))/p := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have hb := h.big
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h.pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=2000)
    (by omega) (by omega) (by decide) (by omega) (by decide) h.enough rfl (by omega) yl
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
  have z' := Nat.mul_le_mul_left r (pp.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2000 z) _))
  have curve : 1600*(r+1) + r*(8*r) ≤ r*2000 := by
    have : r*r + 200 ≤ 50*r := by
      have ex := Nat.mul_le_mul_right (r-5) hi
      have eq : r*(r-5) + r*5 = r*r := by rw [← Nat.mul_add, Nat.sub_add_cancel lo]
      have eq' : 45*(r-5) + 45*5 = 45*r := by rw [← Nat.mul_add, Nat.sub_add_cancel lo]
      omega
    rw [Nat.mul_left_comm r 8, Nat.mul_comm r 2000]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 400 * (r+1) by omega)
  have bound := Nat.mul_le_mul_right (u^(r+1)) curve
  rw [mul_add r,← mul_assoc r (8*r),← mul_assoc r (2000*1),mul_one] at z'
  rw [add_mul] at bound
  rw [show 400*(r+1)*(4*u^(r+1)) = 1600*(r+1)*u^(r+1) by ring]
  rw [show 400*(r+1)*(5*r*(∑ p ∈ band u r, u^(r+1)/p)) =
      r*(2000*((r+1)*(∑ p ∈ band u r, u^(r+1)/p))) by ring]
  omega


#print axioms band_weight
end E1189.Simple
