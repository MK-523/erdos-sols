import Against

/-! # Counting restricted assignments at pairs of large coordinates -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

namespace Against
variable (a : d.Against)

def edgeOn (v : d.Pair) : Finset (Fin (d.R v.val.1) × Fin (d.R v.val.2)) :=
  univ.filter fun u => a.on (d.cross ⟨v,u⟩)

def forwardEdges (p q : P) : Finset (ℕ × ℕ) :=
  if h : p < q ∧ d.group p ≠ d.group q then
    let v : d.Pair := ⟨(p,q),h⟩
    (a.edgeOn v).image fun u =>
      ((a.target (d.cross ⟨v,u⟩) (d.bigIx p)).val, (a.target (d.cross ⟨v,u⟩) (d.bigIx q)).val)
  else ∅

def edges (p q : P) : Finset (ℕ × ℕ) :=
  if p < q then a.forwardEdges p q else (a.forwardEdges q p).image Prod.swap

theorem edges_symm : E1189.Gate.SymmetricOn a.edges univ := by
  intro p _ q _ hp x y
  rcases lt_or_gt_of_ne hp with hl|hg
  · simp only [edges,if_pos hl,if_neg (not_lt.mpr hl.le)]
    intro h
    exact mem_image.mpr ⟨(x,y),h,rfl⟩
  · simp only [edges,if_pos hg,if_neg (not_lt.mpr hg.le)]
    intro h
    obtain ⟨⟨w,z⟩,hw,hz⟩ := mem_image.mp h
    cases hz
    exact hw

theorem edgeOn_size (v : d.Pair) :
    (a.edgeOn v).card ≤ d.R v.val.1 * d.R v.val.2 := by
  apply le_trans (card_le_univ _)
  simp

theorem forward_size (p q : P) :
    (a.forwardEdges p q).card ≤ d.R p * d.R q := by
  unfold forwardEdges
  split
  · next h => exact card_image_le.trans (a.edgeOn_size ⟨(p,q),h⟩)
  · simp

theorem edges_size (p q : P) : (a.edges p q).card ≤ d.R p * d.R q := by
  unfold edges
  split
  · exact a.forward_size p q
  · rw [mul_comm]
    exact card_image_le.trans (a.forward_size q p)

theorem cross_on (eq : ∀ p q, d.group p ≠ d.group q → (a.edges p q).card = d.R p * d.R q)
    (u : d.XRow) : a.on (d.cross u) := by
  obtain ⟨⟨⟨p,q⟩,hp,hg⟩,u⟩ := u
  have e := eq p q hg
  rw [edges,if_pos hp,forwardEdges,dif_pos ⟨hp,hg⟩] at e
  let v : d.Pair := ⟨(p,q),hp,hg⟩
  have low : d.R p * d.R q ≤ (a.edgeOn v).card := e.ge.trans card_image_le
  have full : a.edgeOn v = univ := eq_of_subset_of_card_le (subset_univ _) (by
    simpa [v] using low)
  exact (mem_filter.mp (show u ∈ a.edgeOn v from full.symm ▸ mem_univ _)).2

def grid (δ : P → ℕ) : Force.Grid I P (fun i => Fin (d.g i)) Vector a.Outcome ℕ where
  group := d.group
  z := d.zero
  missed := a.missed
  sel := a.sel
  eligible := a.eligible
  D := a.dom
  B := a.edges
  R := d.R
  d := δ
  A := d.A
  missing := a.missing
  pins p q := (a.edges p q).card
  X := Random.X a.hit
  Ω := Random.outcomes a.W
  good := Random.good a.hit d.h

end Against
end E1189.Construct.Data
