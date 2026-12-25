import DenseSteps
import BaseDenseFine
import Mathlib.Data.Nat.Choose.Bounds

/-! # Bounding the number of eligible subsets per large tuple -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 1900000
variable {t b x u : ℕ} {s : Scale t} {P E : Finset ℕ}
variable (m : Partition s b x)

theorem groups_small (h : Aux.Fine s.r s.c t (K₀ s) b u) : m.I.card ≤ u^2 := by
  have := s.bounds
  have u1 := h.log_count (by omega)
  have u2 := h.room
  have pos : 0 < Aux.digits s.r s.c := by unfold Aux.digits;omega
  have a := Nat.le_mul_of_pos_right (s.r+4*K₀ s*((Aux.L s.r+1)*s.c)) pos
  unfold Aux.cost at u2
  apply m.count.trans
  apply (Nat.mul_le_mul_left _ u1).trans
  rw [←Nat.mul_assoc,pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem small_sets (h : Aux.Fine s.r s.c t (K₀ s) b u) :
    ((subsets m).filter (fun J => J.card ≤ 2*s.r)).card ≤ b := by
  have sub : (subsets m).filter (fun J => J.card ≤ 2*s.r) ⊆
      (range (2*s.r+1)).biUnion (fun j => m.I.powersetCard j) := by
    intro J hJ
    obtain ⟨mem,le⟩ := mem_filter.mp hJ
    exact mem_biUnion.mpr ⟨J.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp mem).1,rfl⟩⟩
  have up : 0 < u := by have := h.big;omega
  have lim : 2*s.r+1 ≤ u := by
    have u1 := (Nat.le_self_pow (by have := Aux.A_large s.r; omega :
      2*(16*Aux.A s.r) ≠ 0) _).trans h.enough
    unfold Aux.A at u1
    omega
  apply ((card_le_card sub).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _i ∈ range (2*s.r+1), (u^2)^(2*s.r) := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      apply (Nat.choose_le_pow _ _).trans
      exact (Nat.pow_le_pow_left (groups_small m h) _).trans
        (Nat.pow_le_pow_right (Nat.pow_pos up) (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ ≤ u^Aux.L s.r := by
      rw [sum_const,card_range,smul_eq_mul,←pow_mul]
      apply (Nat.mul_le_mul_right _ lim).trans
      rw [←pow_succ']
      have := Aux.L_large s.r
      unfold Aux.A at this
      exact Nat.pow_le_pow_right up (by omega)
    _ ≤ b := h.left

theorem subset_length (h : s.At b x) {J : Finset m.ι} (hj : J ∈ subsets m)
    (hp : P ∈ tuples s b) (a : 0 < (caps m E P J).card) :
    J.card ≤ 2*s.r := by
  obtain ⟨z,hz⟩ := card_pos.mp a
  obtain ⟨_,zp,_,_,lim⟩ := mem_filter.mp hz
  have sub := mem_powerset.mp (mem_filter.mp hj).1
  have low : (b^2)^J.card ≤ ∏ j ∈ J,m.U j := by
    rw [←prod_const]
    apply prod_le_prod'
    intro j hJ
    obtain ⟨q,hq⟩ := m.inhabited j (sub hJ)
    have q1 : q ∈ band (b^s.d) (b^s.c) :=
      m.exact_band ▸ (show q ∈ m.I.biUnion m.G from mem_biUnion.mpr ⟨j,sub hJ,hq⟩)
    have := s.bounds
    have pow : b^2 ≤ b^s.d := Nat.pow_le_pow_right h.pos (by omega)
    exact pow.trans (((mem_Ioc.mp (mem_filter.mp q1).1).1.le).trans
      (m.fits j (sub hJ) q hq).1)
  have high := low.trans ((Nat.le_mul_of_pos_left _ zp).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < ∏ p ∈ P,p from prod_pos fun p mp =>
      (band_prime ((mem_filter.mp hp).2.primes p mp)).pos)).trans lim))
  rw [←pow_mul] at high
  have := (Nat.pow_le_pow_iff_right (show 1 < b from h.base)).mp (high.trans h.top)
  omega

def grid (s : Scale t) (b : ℕ) (P : Finset ℕ) := (b^s.τ)^(P.card-1)
def positions (s : Scale t) (b : ℕ) := ∑ P ∈ tuples s b, grid s b P

theorem spaces (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u)
    (E : Finset ℕ) (hp : P ∈ tuples s b) :
    (∑ J ∈ subsets m, (caps m E P J).card) < grid s b P := by
  let A := (subsets m).filter fun J => J.card ≤ 2*s.r
  have eq : (∑ J ∈ subsets m, (caps m E P J).card) = ∑ J ∈ A, (caps m E P J).card := by
    symm
    apply sum_subset (filter_subset _ _)
    intro J hj out
    by_contra ne
    exact out (mem_filter.mpr ⟨hj,subset_length m h hj hp (Nat.pos_of_ne_zero ne)⟩)
  rw [eq]
  calc
    _ ≤ ∑ _J ∈ A,b^s.a := by
      apply sum_le_sum
      intro J _
      simpa using card_le_card (show caps m E P J ⊆ Icc 1 (b^s.a) from filter_subset _ _)
    _ ≤ b^(s.a+1) := by
      rw [sum_const,smul_eq_mul,pow_succ']
      exact Nat.mul_le_mul_right _ (small_sets m f)
    _ < b^s.τ := by
      have := s.grid
      have := s.bounds
      exact (Nat.pow_lt_pow_iff_right (show 1 < b from h.base)).mpr (by omega)
    _ ≤ grid s b P := by
      have many := (mem_filter.mp hp).2.allowed.many
      have le : (support b P).card ≤ P.card := card_image_le
      exact Nat.le_self_pow (by omega : P.card-1 ≠ 0) _

#print axioms spaces
end E1189.Dense
