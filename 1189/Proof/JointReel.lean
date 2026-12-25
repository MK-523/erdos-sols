import JointInversion
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}


structure Reel (K : Type) (n v a : ℕ) where
  singles : Finset ℕ
  triggers : Finset ℕ
  digit : ℕ → K
  size : singles.card + triggers.card + v = n
  stock : ∀ d, a ≤ (triggers.filter fun t => digit t = d).card

namespace Reel
variable {K : Type} {n v a : ℕ} (L : Reel K n v a)
abbrev Label := ↥L.singles ⊕ ↥L.triggers
def limit : L.Label → Finset K
  | .inl _ => ∅
  | .inr t => {L.digit t.val}

variable {Z : K → Type} (on : L.Label → Prop) (hits : L.Label → Fin n)
    (mark : L.Label → ∀ d, Z d) (pos : 0 < n) (base : ∀ d, Z d)
def rows : SharpTrigger.Data K (Fin n) Z a v where
  singles := L.singles
  triggers := L.triggers
  available := L.singles.filter fun i => ∃ h, on (.inl ⟨i,h⟩)
  active := L.triggers.filter fun i => ∃ h, on (.inr ⟨i,h⟩)
  subS := filter_subset _ _
  subT := filter_subset _ _
  digit := L.digit
  test i := if h : i ∈ L.triggers then mark (.inr ⟨i,h⟩) (L.digit i) else base (L.digit i)
  singleHit i := if h : i ∈ L.singles then hits (.inl ⟨i,h⟩) else ⟨0,pos⟩
  triggerHit i := if h : i ∈ L.triggers then hits (.inr ⟨i,h⟩) else ⟨0,pos⟩
  size := L.size.trans (Fintype.card_fin n).symm
  stock := L.stock

theorem needed (no : ¬ (L.rows on hits mark pos base).lost) : ∀ l, on l := by
  rw [SharpTrigger.Data.lost,not_or,not_not,not_not] at no
  rintro (i|i)
  · have h : i.val ∈ (L.rows on hits mark pos base).available := no.1.symm ▸ i.property
    exact (mem_filter.mp h).2.choose_spec
  have h : i.val ∈ (L.rows on hits mark pos base).active := no.2.symm ▸ i.property
  exact (mem_filter.mp h).2.choose_spec

theorem misses (z : ∀ d, Z d) (w : Fin n) (E : Finset (Fin n))
    (ok : w ∈ (L.rows on hits mark pos base).free z E)
    (l : L.Label) (u : on l) (eq : w = hits l)
    (tested : ∀ d ∈ L.limit l, z d = mark l d) : False := by
  let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  apply (mem_sdiff.mp ok).2
  apply mem_union_left
  rcases l with i|i
  · apply mem_union_left
    exact mem_image.mpr ⟨i.val,mem_filter.mpr ⟨i.property,i.property,u⟩,
      by simp [rows,i.property,eq]⟩
  apply mem_union_right
  refine mem_image.mpr ⟨i.val,mem_filter.mpr ⟨mem_filter.mpr ⟨i.property,i.property,u⟩,?_⟩,?_⟩
  · simpa only [rows,dif_pos i.property] using tested (L.digit i.val) (by simp [limit])
  simp [rows,i.property,eq]

#print axioms needed
#print axioms misses
end Reel
end E1189.Joint
