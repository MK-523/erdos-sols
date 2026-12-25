import Against
import RandomLabels

/-!
# Medium labels after an arbitrary reassignment

The data are the actual row labels and their target grid points from
Against. Even coincident residues are allowed. The only extra parameters
are numerical bounds on the sizes of the prescribed blocks.
-/

noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

structure MediumBounds (d : Data I P Q) (B : P → ℕ) (deg m : ℕ) : Prop where
  rpos : ∀ b, 0 < d.r b
  hi : ∀ b, d.q b ≤ m
  width : ∀ p b, d.r b * d.t p b ≤ B p
  mp : 0 < m
  dp : 0 < deg
  bp : ∀ p, 0 < B p
  scale : ∀ p, 200 * (d.A p + deg * B p) ≤ d.h p
  degree : Fintype.card P * (1 + ∑ p, d.A p) * m < 2^deg

namespace Against
variable (a : d.Against)

def mediumOn (b : Q) : Finset (Fin (d.q b - d.r b)) :=
  univ.filter fun u => a.on (d.medium ⟨b,u⟩)

theorem qFree_count (b : Q) :
    d.q b ≤ (a.qFree b).card + (a.mediumOn b).card := by
  have h := Random.leftover_count (univ : Finset (Fin (d.q b))) (a.mediumOn b)
    (fun u => a.target (d.medium ⟨b,u⟩) (d.medIx b))
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem qFree_le (b : Q) : (a.qFree b).card ≤ d.q b := by
  simpa only [Fintype.card_fin] using card_le_univ (a.qFree b)

theorem mediumOn_le (b : Q) : (a.mediumOn b).card ≤ d.q b - d.r b := by
  simpa only [Fintype.card_fin] using card_le_univ (a.mediumOn b)

theorem qFree_ge (fit : d.Fits) (b : Q) : d.r b ≤ (a.qFree b).card := by
  have := a.qFree_count b
  have := a.mediumOn_le b
  have := fit.medium b
  omega

theorem pairs_le (p : P) (b : Q) : a.pairs p b ≤ d.r b * d.t p b := by
  simpa only [pairs,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    card_le_univ (a.mixedOn p b)

theorem hits_le (p : P) (b : Q) : (∑ v, a.hit p b v) ≤ a.pairs p b := by
  let target := fun u : Fin (d.t p b) × Fin (d.r b) =>
    a.target (d.mixed ⟨p,b,u⟩) (d.medIx b)
  have bound := Random.matches_count (a.qFree b) (a.mixedOn p b) target
  refine le_trans ?_ bound
  apply sum_le_sum
  intro v _
  apply card_le_card
  intro u hu
  simp only [mixedAt,mem_filter,target] at hu ⊢
  exact hu

variable {B : P → ℕ} {deg m : ℕ}

theorem randomValid (fit : d.Fits) (bds : d.MediumBounds B deg m) :
    Random.Valid a.hit d.t d.h d.r a.pairs B deg m where
  rpos := bds.rpos
  lo b := by
    rw [Fintype.card_coe]
    exact a.qFree_ge fit b
  hi b := by
    rw [Fintype.card_coe]
    exact (a.qFree_le b).trans (bds.hi b)
  available := a.pairs_le
  hits := a.hits_le
  width p b := (a.pairs_le p b).trans (bds.width p b)
  mp := bds.mp
  dp := bds.dp
  bp := bds.bp
  scale := bds.scale
  degree := bds.degree

theorem medium_full (eq : ∀ b, Fintype.card (a.W b) = d.r b) :
    ∀ u : d.QRow, a.on (d.medium u) := by
  rintro ⟨b,u⟩
  have n := eq b
  change Fintype.card ↥(a.qFree b) = d.r b at n
  rw [Fintype.card_coe] at n
  have le : (univ : Finset (Fin (d.q b - d.r b))).card ≤ (a.mediumOn b).card := by
    rw [card_univ,Fintype.card_fin]
    have bound := a.qFree_count b
    omega
  have all := eq_of_subset_of_card_le (subset_univ (a.mediumOn b)) le
  exact (mem_filter.mp (show u ∈ a.mediumOn b by rw [all]; exact mem_univ _)).2

theorem mixed_full (eq : ∀ p b, a.pairs p b = d.r b * d.t p b) :
    ∀ u : d.MRow, a.on (d.mixed u) := by
  rintro ⟨p,b,u⟩
  have le : (univ : Finset (Fin (d.t p b) × Fin (d.r b))).card ≤ (a.mixedOn p b).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]
    exact (eq p b).symm.le
  have all := eq_of_subset_of_card_le (subset_univ (a.mixedOn p b)) le
  exact (mem_filter.mp (show u ∈ a.mixedOn p b by rw [all]; exact mem_univ _)).2

theorem medium_mixed (fit : d.Fits) (bds : d.MediumBounds B deg m)
    (ordinary : ∀ b, ∃ p, 0 < d.t p b)
    (noDeficit : ∀ p, ∀ e : ℕ,
      ((Random.outcomes a.W).card - (Random.good a.hit d.h).card) * d.A p * e <
        (Random.outcomes a.W).card →
      (Random.outcomes a.W).card * d.A p * e <
        (∑ w ∈ Random.outcomes a.W, Random.X a.hit p w) * e + (Random.outcomes a.W).card) :
    (∀ u : d.QRow, a.on (d.medium u)) ∧ (∀ u : d.MRow, a.on (d.mixed u)) := by
  obtain ⟨first,second⟩ := (a.randomValid fit bds).all ordinary noDeficit
  exact ⟨a.medium_full first,a.mixed_full second⟩

#print axioms randomValid
#print axioms medium_mixed
end Against
end E1189.Construct.Data

