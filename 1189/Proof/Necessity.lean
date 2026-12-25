import ConstructAgainst
import ConstructCount
import ForceAgainst
import RandomAgainst
import Force
import Block

/-! # All seven rows are indispensable, even under arbitrary reassignment

The hypotheses are numerical relations between finite parameters.
The covering solution, the exceptional set, eligibility, and all remaining
value sets are derived internally.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}


/-- Numerical parameters certifying the room and concentration inequalities. -/
structure Params (P : Type) where
  room : P → ℕ
  maxR : ℕ
  B : P → ℕ
  deg : ℕ
  m : ℕ

structure Bounds (d : Data I P Q) (c : Params P) : Prop where
  fit : d.Fits
  gate : ∀ i, 1 < d.g i
  groups : Function.Surjective d.group
  tall : ∀ p, 200 ≤ d.h p
  balanced : ∀ p j, d.h p / 21 ≤ (univ.filter fun u => d.axis p u = j).card
  concentration : d.MediumBounds c.B c.deg c.m
  ordinary : ∀ b, ∃ p, 0 < d.t p b
  positive : ∀ p, 0 < d.R p
  tester : ∀ p, ∃ q, d.group p ≠ d.group q ∧ ∀ b, d.t q b = 0
  big : ∀ p, d.R p ≤ c.maxR
  margin : ∀ p, 100 * (c.room p + d.R p * (2 * c.maxR)) ≤ d.h p
  roomPos : ∀ p, 0 < c.room p
  small : ∀ p, 4 * (d.R p : ℚ) * (∑ q, (d.R q : ℚ) / c.room q) ≤ c.room p

namespace Against
variable {c : Params P} (a : d.Against)

theorem fiber_size (room : P → ℕ) (i : I) :
    (Force.fiber (a.grid room) i).card = d.J i := by
  simp only [Force.fiber,grid,J,Group,Fintype.card_subtype]
  apply congrArg Finset.card
  ext p
  constructor <;> intro hp <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩

theorem valid (h : d.Bounds c) (cov : a.Covers) :
    Force.Valid (a.grid c.room) := by
  have v := a.randomValid h.fit h.concentration
  refine {
    glower := a.gate_lower
    nonempty := ?_
    slower := ?_
    unique := a.unique h.tall h.balanced
    sub := subset_univ _
    budget := v.budget
    rare := v.rare
    positive := h.positive
    tester := ?_
    symm := a.edges_symm
    counts := fun p q _ => ⟨le_rfl, a.edges_size p q⟩
    dpos := h.roomPos
    small := h.small
    space := ?_
    account := fun w _ s _ o _ p => a.account h.fit w s o p
    cover := fun w hw s hs o _ => a.blocked cov w hw s hs o }
  · intro i
    obtain ⟨p,hp⟩ := h.groups i
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  · intro i
    rw [a.fiber_size]
    exact a.sel_lower h.fit _
  · intro p
    obtain ⟨q,ne,z⟩ := h.tester p
    exact ⟨q,ne,fun w _ => v.zero q z w⟩
  · intro w _ s _ o ho p ne F few
    exact a.space h.fit c.room c.maxR h.big h.margin w s o p
      ((Random.mem_good a.hit d.h o).mp ho p) ne F few

theorem necessary [Nontrivial I] (h : d.Bounds c) (cov : a.Covers) :
    ∀ l, a.on l := by
  let gateNontriv : ∀ i, Nontrivial (Fin (d.g i)) := fun i =>
    ⟨⟨⟨0,d.gatePos i⟩,⟨1,h.gate i⟩,by simp⟩⟩
  have f := Force.rigidity (a.valid h cov)
  obtain ⟨qm,mm⟩ := a.medium_mixed h.fit h.concentration h.ordinary f.noDeficit
  intro l
  rcases l with z|⟨i,v⟩|w|⟨p,v⟩|⟨p,v⟩|w|w
  · exact a.gate_full f.gates z
  · exact a.sel_full h.fit i ((f.selectors i).trans (a.fiber_size _ i)) v
  · exact qm w
  · exact (a.from_missing (p:=p) (f.available p)).1 v
  · exact (a.from_missing (p:=p) (f.available p)).2 v
  · exact mm w
  · exact a.cross_on f.pairs w

#print axioms necessary
end Against
end E1189.Construct.Data
