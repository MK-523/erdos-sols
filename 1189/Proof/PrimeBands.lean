import Prefix
import Synthesis
/-! A fixed-width interval lemma for primes. The only input on prime
distribution is the factorial estimate in Prefix. -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}

open FactorialSieve

def band (u r : ℕ) := (range (u^(r+1)+1)).filter fun p => p.Prime ∧ u^r < p

theorem mem_band {p : ℕ} : p ∈ band u r ↔ p.Prime ∧ u^r < p ∧ p ≤ u^(r+1) := by
  simp only [band,mem_filter,mem_range,Nat.lt_succ_iff]
  tauto

structure Huge (u : ℕ) : Prop where
  big : 10^12 ≤ u
  enough : 2000^(2*2000) ≤ u

theorem Huge.pos (h : Huge u) : 0 < u := by have := h.big; omega

theorem Bigger (h : Huge u) {i j : ℕ} (hl : i < j) :
    10^12 * u^i ≤ u^j :=
  (Nat.mul_le_mul_right _ h.big).trans (by
    rw [← pow_succ']; exact Nat.pow_le_pow_right h.pos hl)

theorem band_mass (h : Huge u) (lo : 1 ≤ r) (hi : r ≤ 81) :
    u^(r+1) ≤ 200 * ∑ p ∈ band u r, (u^(r+1))/p := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have hb := h.big
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h.pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=2000)
    (by omega) lo (by decide) lo (by decide) h.enough rfl (by omega) yl
  have incl : (n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ u^(r+1))) ⊆
      band u r := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    rw [root] at hp
    exact mem_band.mpr ⟨Nat.prime_of_mem_primeFactors hm,hp,hp'⟩
  have z : (∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ u^(r+1),
      depth u r p * (u^(r+1)/p)) ≤ 82 * ∑ p ∈ band u r, (u^(r+1)/p) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset incl)
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,lim⟩ := mem_band.mp (incl hp)
    apply Nat.mul_le_mul_right
    exact ((depth_le_iff r _ (by omega) pr.one_lt).mpr lim).trans (by omega)
  have z' := Nat.mul_le_mul_right (u^(r+1)) (show 8*r ≤ 648 by omega)
  omega

theorem band_card (h : Huge u) (lo : 1 ≤ r) (hi : r ≤ 81) :
    u^r ≤ 200 * (band u r).card := by
  have aux : (∑ p ∈ band u r, u^(r+1)/p) ≤ (band u r).card*u := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,lt,_⟩ := mem_band.mp hp
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (by
      rw [pow_succ']; exact Nat.mul_le_mul_left _ lt.le)) pr.pos
  have := (band_mass h lo hi).trans (Nat.mul_le_mul_left _ aux)
  rw [pow_succ,← Nat.mul_assoc] at this
  exact Nat.le_of_mul_le_mul_right this h.pos

theorem band_slots (h : Huge u) (lo : 1 ≤ r) (hi : r ≤ 81) :
    u^100 ≤ 200 * ∑ p ∈ band u r, u^100/p := by
  let v := u^(100-(r+1))
  have eq : v * u^(r+1) = u^100 := by
    unfold v
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc
    u^100 = v * u^(r+1) := eq.symm
    _ ≤ v * (200 * ∑ p ∈ band u r, u^(r+1)/p) :=
      Nat.mul_le_mul_left _ (band_mass h lo hi)
    _ ≤ _ := by
      rw [Nat.mul_left_comm, mul_sum]
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro p hp
      apply (Nat.le_div_iff_mul_le (mem_band.mp hp).1.pos).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)).trans eq.le

def cap (u p : ℕ) := (u^100/p)/2

theorem cap_good (h : Huge u) {p : ℕ} (lo : u^79 < p) (hi : p ≤ u^82) :
    1 ≤ cap u p ∧ cap u p ≤ u^21 ∧ 2 * cap u p * p ≤ u^100 := by
  have hp : 0 < p := by omega
  have h2 : 2 ≤ u^100/p := (Nat.le_div_iff_mul_le hp).mpr (by
    have := Bigger h (show 82 < 100 by decide)
    omega)
  have hup : u^100/p ≤ u^21 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.div_mul_le_self _ _).trans (by
      have cc := Nat.mul_le_mul_left (u^21) lo.le
      rw [← pow_add] at cc
      exact cc)
  unfold cap
  refine ⟨by omega,by omega,?_⟩
  exact (Nat.mul_le_mul_right _ (show 2 * (u^100/p/2) ≤ u^100/p by omega)).trans
    (Nat.div_mul_le_self _ _)

theorem band_cap (h : Huge u) (lo : 79 ≤ r) (hi : r ≤ 81) :
    u^100 ≤ 600 * ∑ p ∈ band u r, cap u p := by
  apply (band_slots h (by omega : 1 ≤ r) hi).trans
  rw [show 600 = 200*3 by decide,Nat.mul_assoc, mul_sum  _ _ (3:ℕ)]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hl,hu⟩ := mem_band.mp hp
  have ins := (cap_good h ((Nat.pow_le_pow_right h.pos lo).trans_lt hl)
    (hu.trans (Nat.pow_le_pow_right h.pos (by omega)))).1
  unfold cap at *
  omega

#print axioms band_cap
end E1189.Simple
