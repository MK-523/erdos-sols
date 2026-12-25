import JointFlat
import JointPlanForward
import JointEssential
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
namespace Plan
variable (c : Plan z d R)

open Chain
variable {x U A r : ℕ} {lo : Prime m N → ℕ}

theorem localTests (u : c.Bounds x U A r lo) (complete : Forward.Complete z R)
    (cop : ∀ i j, i ≠ j → (c.lengths i).Coprime (c.lengths j)) :
    CoordinateData c.lengths c.axes := by
  have small : z.sets.card ≤ R := by
    have t := u.lim.r
    nlinarith
  obtain ⟨f,hf⟩ := c.forward u.par.rp small complete
  refine ⟨c.lengths_pos,cop,⟨fun l => c.pack (f l),?_⟩,?_⟩
  · intro y
    obtain ⟨l,_,h⟩ := hf (c.unpack y)
    exact ⟨l,by simpa only [c.repack] using (c.pack_iff _ _ l).mpr h⟩
  intro use g deleted
  left
  by_contra! all
  have cov : c.Cover use (fun l => c.unpack (g l)) := by
    intro y
    obtain ⟨l,hl,hit⟩ := all (c.pack y)
    refine ⟨l,hl,(c.pack_iff _ _ l).mp ?_⟩
    rw [c.repack]
    exact hit
  obtain ⟨l,e⟩ := deleted
  exact e (c.essential use _ u cov l)

#print axioms localTests
end Plan
end E1189.Joint
