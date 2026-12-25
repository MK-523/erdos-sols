import JointPlanAxis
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
def pack (w : c.World) : Points c.lengths
  | .inl i => w.gate i
  | .inr (.inl (i,t)) => w.ls i t
  | .inr (.inr (.inl (j,t))) => w.ms j t
  | .inr (.inr (.inr (.inl p))) => w.lg p
  | .inr (.inr (.inr (.inr q))) => w.md q

def unpack (w : Points c.lengths) : c.World :=
  ⟨fun i => w (c.cg i),fun i t => w (c.cl i t),fun j t => w (c.cm j t),
   fun p => w (c.cp p),fun q => w (c.cq q)⟩

theorem repack (w : Points c.lengths) : c.pack (c.unpack w) = w := by
  funext i
  rcases i with i|⟨i,t⟩|⟨j,t⟩|p|q <;> rfl

theorem packed_digit (w v : c.World) (i : Fin m) (t : Option (Fin d)) :
    c.pack w (c.cd i t) = c.pack v (c.cd i t) ↔ w.val i t = v.val i t := by
  cases t <;> rfl

theorem pack_iff (w v : c.World) (l : c.Label) :
    (∀ i ∈ c.axes l, c.pack w i = c.pack v i) ↔ c.Hit w v l := by
  rcases l with l|l|l|l|l|l|l <;>
    simp only [axes,Hit,Finset.forall_mem_insert,Finset.forall_mem_union,
      Finset.forall_mem_image,Finset.mem_univ,true_implies,Book.medium,packed_digit]
  · exact funext_iff.symm
  · exact funext_iff.symm
  · exact funext_iff.symm
  · rfl
  · rfl
  · exact (and_comm.trans (and_congr funext_iff.symm Iff.rfl))
  · rfl

#print axioms pack_iff
end Plan
end E1189.Joint
