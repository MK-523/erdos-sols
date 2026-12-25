import JointAssign
import JointExtraCount

/-! # Prime axes of every typed label -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

abbrev Coord (_ : Plan z d R) := Fin m ⊕ (Fin m × Fin d) ⊕ (J × Fin d) ⊕ Prime m N ⊕ Sigma Q

abbrev cg (i : Fin m) : c.Coord := .inl i
abbrev cl (i : Fin m) (t : Fin d) : c.Coord := .inr (.inl (i,t))
abbrev cm (j : J) (t : Fin d) : c.Coord := .inr (.inr (.inl (j,t)))
abbrev cp (p : Prime m N) : c.Coord := .inr (.inr (.inr (.inl p)))
abbrev cq (q : Sigma Q) : c.Coord := .inr (.inr (.inr (.inr q)))
def cd (i : Fin m) : Option (Fin d) → c.Coord
  | none => c.cg i
  | some t => c.cl i t

def lengths : c.Coord → ℕ
  | .inl i => c.g i
  | .inr (.inl (i,t)) => c.h i t
  | .inr (.inr (.inl (j,t))) => c.k j t
  | .inr (.inr (.inr (.inl p))) => c.p p
  | .inr (.inr (.inr (.inr q))) => c.q q

def axes : c.Label → Finset c.Coord
  | .inl _ => univ.image c.cg
  | .inr (.inl l) => univ.image (c.cl l.1)
  | .inr (.inr (.inl l)) => univ.image (c.cm l.1)
  | .inr (.inr (.inr (.inl l))) =>
    insert (c.cp l.1) (((c.big l.1).limit l.2).image (c.cd l.1.1))
  | .inr (.inr (.inr (.inr (.inl l)))) =>
    insert (c.cq l.1) (((c.mid l.1).limit l.2).image (c.cm l.1.1))
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) =>
    insert (c.cp (c.ep l)) (univ.image c.cg)
  | .inr (.inr (.inr (.inr (.inr (.inr l))))) =>
    (b.lg l.val).image c.cp ∪ (b.medium l.val).image c.cq

theorem lengths_gt (i : c.Coord) : 1 < c.lengths i := by
  rcases i with i|⟨i,t⟩|⟨j,t⟩|p|q
  · exact c.ag i
  · exact c.ah i t
  · exact c.ak j t
  · exact c.ap p
  exact c.aq q

theorem lengths_pos (i : c.Coord) : 0 < c.lengths i :=
  Nat.lt_trans Nat.zero_lt_one (c.lengths_gt i)

#print axioms lengths_gt
end E1189.Joint.Plan
