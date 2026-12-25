import Prefix
import Synthesis
/-! A fixed-width interval lemma for primes. The only input on prime
distribution is the factorial estimate in Prefix. -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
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
  enough : 40000^(2*40000) ≤ u

theorem Huge.pos (h : Huge u) : 0 < u := by have := h.big; omega

theorem Bigger (h : Huge u) {i j : ℕ} (hl : i < j) :
    10^12 * u^i ≤ u^j :=
  (Nat.mul_le_mul_right _ h.big).trans (by
    rw [← pow_succ']; exact Nat.pow_le_pow_right h.pos hl)

theorem band_mass (h : Huge u) (lo : 1 ≤ r) (hi : r ≤ 1200) :
    u^(r+1) ≤ 2000 * ∑ p ∈ band u r, (u^(r+1))/p := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have hb := h.big
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h.pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=40000)
    (by omega) lo (by decide) lo (by decide) h.enough rfl (by omega) yl
  have incl : (n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ u^(r+1))) ⊆
      band u r := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    rw [root] at hp
    exact mem_band.mpr ⟨Nat.prime_of_mem_primeFactors hm,hp,hp'⟩
  have z : (∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ u^(r+1),
      depth u r p * (u^(r+1)/p)) ≤ 1201 * ∑ p ∈ band u r, (u^(r+1)/p) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset incl)
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,lim⟩ := mem_band.mp (incl hp)
    apply Nat.mul_le_mul_right
    exact ((depth_le_iff r _ (by omega) pr.one_lt).mpr lim).trans (by omega)
  have z' := Nat.mul_le_mul_right (u^(r+1)) (show 8*r ≤ 9600 by omega)
  omega

theorem band_card (h : Huge u) (lo : 1 ≤ r) (hi : r ≤ 1200) :
    u^r ≤ 2000 * (band u r).card := by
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

def cap (u p : ℕ) := (u^1200/p)/2

theorem cap_good (h : Huge u) {p : ℕ} (lo : u^802 < p) (hi : p ≤ u^1193) :
    1 ≤ cap u p ∧ cap u p ≤ u^398 ∧ 2 * cap u p * p ≤ u^1200 := by
  have hp : 0 < p := by omega
  have h2 : 2 ≤ u^1200/p := (Nat.le_div_iff_mul_le hp).mpr (by
    have := Bigger h (show 1193 < 1200 by decide)
    omega)
  have hup : u^1200/p ≤ u^398 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.div_mul_le_self _ _).trans (by
      have cc := Nat.mul_le_mul_left (u^398) lo.le
      rw [← pow_add] at cc
      exact cc)
  unfold cap
  refine ⟨by omega,by omega,?_⟩
  exact (Nat.mul_le_mul_right _ (show 2 * (u^1200/p/2) ≤ u^1200/p by omega)).trans
    (Nat.div_mul_le_self _ _)


#print axioms band_card
end E1189.Wide
