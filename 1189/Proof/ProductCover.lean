import Necessity
import Coordinates

/-! # The nonbase rows on the integer line -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

open Chain
def outsideProduct (d : Data I P Q) := Moduli d.width d.supp

theorem support_used [Nonempty I] (d : Data I P Q) (l : d.Label) :
    (d.supp l).Nonempty := by
  rcases l with z|⟨i,v⟩|⟨b,v⟩|⟨p,v⟩|⟨p,v⟩|⟨p,b,v⟩|⟨⟨⟨p,q⟩,hp,hg⟩,v⟩ <;>
    simp [supp]

theorem cover_and_force [Nontrivial I] {c : Params P} (bound : d.Bounds c)
    (large : ∀ j, 1 < d.width j)
    (cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)) :
    Realized d.outsideProduct ∧ Essential d.outsideProduct := by
  have pos : ∀ j, 0 < d.width j := fun j => Nat.zero_lt_of_lt (large j)
  refine transfer d.width cop d.supp pos (bound.fit.targets pos) ?_
  intro use f h
  exact Against.necessary ⟨use,f⟩ bound h

#print axioms cover_and_force
end E1189.Construct.Data
