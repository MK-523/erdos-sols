import JointConservation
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

namespace Book
variable {Z : Type}

def decode (T : Finset Z) (p : Fin T.card) : ↥T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm p

def encode (T : Finset Z) (z : Z) : ℕ :=
  if h : z ∈ T then ((Fintype.equivFinOfCardEq (Fintype.card_coe T)) (⟨z,h⟩ : ↥T)).val
  else T.card

theorem compatible (T : Finset Z) (z : Z) (p : Fin T.card) (hit : (decode T p).val = z) :
    p.val = encode T z := by
  subst z
  rw [encode,dif_pos (decode T p).property]
  simp [decode]

variable (b : Book I Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
  {Y : I → Type} (allowed : ∀ i, Finset (Y i)) (val : ℕ → ∀ i, Y i)

/-- The cross rows cover when all individual rows miss the chosen coordinates. -/
def Residual :=
  ∀ y : SharpMarginal.Joint a, (∀ j q, (y j).2 q ∈ (a j).free (y j).1 q) →
    ∀ w : ∀ i, Y i, (∀ i, w i ∈ allowed i) →
    ∃ l ∈ b.labels, l ∈ live ∧ b.agrees a f y l ∧ ∀ i ∈ b.lg l, w i = val l i

theorem residual_finite (c : b.Residual a f live allowed val)
    {y : SharpMarginal.Joint a} (hy : y ∈ b.clear a f U)
    (p : ∀ i, Fin (allowed i).card) :
    ∃ l ∈ b.labels, l ∈ live ∧ b.agrees a f y l ∧
      ∀ i ∈ b.lg l, (p i).val = encode (allowed i) (val l i) := by
  have valid := good_free a (fun z : ↥b.supports => b.raw f z.val) hy
  obtain ⟨l,hl,u,pass,hit⟩ := c y valid (fun i => (decode _ (p i)).val)
    (fun i => (decode _ (p i)).property)
  exact ⟨l,hl,u,pass,fun i hi => compatible _ _ _ (hit i hi)⟩

#print axioms residual_finite
end Book
end E1189.Joint
