import JointPlan
import JointForward
import JointForwardReel

/-! # The intended residues of the typed plan -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

def gateOrder : c.Gates ≃ (∀ i, {v : c.G i // v ≠ c.zero i}) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_pi]
    unfold Gates
    rw [Fintype.card_fin]
    apply prod_congr rfl
    intro i _
    rw [Fintype.card_subtype_compl (fun v : c.G i => v = c.zero i)]
    simp [G])

def largeOrder (i : Fin m) : Fin (N i.val) ⊕ c.LS i ≃ c.L i :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_sub_of_le (c.large i))

def mediumOrder (j : J) : Q j ⊕ c.MS j ≃ c.M j :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le (c.medium j))

def keep (p : Prime m N) (r : Fin R) : c.X p := (c.big p).unused r
def one (p : Sigma Q) : c.Y p := (c.mid p).unused 0

variable (ex : ∀ l : c.Extras, c.X (c.ep l)) (cross : ℕ → ∀ i, c.X i)

/-- A label's fields outside its support are immaterial, so we fill them
from the fixed origin. -/
def intended : c.Label → c.World
  | .inl g => { c.origin with gate := fun i => (c.gateOrder g i).val }
  | .inr (.inl ⟨i,l⟩) =>
      { c.origin with ls := Function.update c.origin.ls i (c.largeOrder i (.inr l)) }
  | .inr (.inr (.inl ⟨j,l⟩)) =>
      { c.origin with ms := Function.update c.origin.ms j (c.mediumOrder j (.inr l)) }
  | .inr (.inr (.inr (.inl ⟨p,l⟩))) =>
      { c.origin with
        lg := Function.update c.origin.lg p ((c.big p).value l)
        ls := Function.update c.origin.ls p.1 (c.largeOrder p.1 (.inl p.2)) }
  | .inr (.inr (.inr (.inr (.inl ⟨p,l⟩)))) =>
      { c.origin with
        md := Function.update c.origin.md p ((c.mid p).value l)
        ms := Function.update c.origin.ms p.1 (c.mediumOrder p.1 (.inl p.2)) }
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) =>
      { c.origin with gate := l.1.val, lg := Function.update c.origin.lg (c.ep l) (ex l) }
  | .inr (.inr (.inr (.inr (.inr (.inr l))))) =>
      { c.origin with lg := cross l.val, md := c.one }

variable (w : c.World) (miss : ∀ l, ¬ c.Hit w (c.intended ex cross l) l)
include miss

theorem open_gate : (active c.zero w.gate).Nonempty := by
  by_contra h
  let t : ∀ i, {v : c.G i // v ≠ c.zero i} :=
    fun i => ⟨w.gate i,(empty_iff c.zero w.gate).mp h i⟩
  obtain ⟨l,eq⟩ := c.gateOrder.surjective t
  apply miss (.inl l)
  change w.gate = fun i => (c.gateOrder l i).val
  rw [eq]

theorem large_slots : ∃ s : Book.Choices N, ∀ i : Fin m,
    w.ls i = c.largeOrder i (.inl (s i.val)) := by
  have yes (i : Fin m) : ∃ p, w.ls i = c.largeOrder i (.inl p) := by
    obtain ⟨p|l,e⟩ := (c.largeOrder i).surjective (w.ls i)
    · exact ⟨p,e.symm⟩
    apply False.elim (miss (.inr (.inl ⟨i,l⟩)) _)
    simpa only [Hit,intended,Function.update_self] using e.symm
  choose p hp using yes
  refine ⟨fun j => if h : j < m then p ⟨j,h⟩ else ⟨0,z.pos j⟩,?_⟩
  intro i
  simp only [dif_pos i.isLt]
  exact hp i

theorem medium_slots : ∃ q : ∀ j, Q j, ∀ j, w.ms j = c.mediumOrder j (.inl (q j)) := by
  apply Classical.axiomOfChoice (β:=Q) (r:=fun j q => w.ms j = c.mediumOrder j (.inl q))
  intro j
  obtain ⟨q|l,e⟩ := (c.mediumOrder j).surjective (w.ms j)
  · exact ⟨q,e.symm⟩
  apply False.elim (miss (.inr (.inr (.inl ⟨j,l⟩))) _)
  simpa only [Hit,intended,Function.update_self] using e.symm

#print axioms open_gate
#print axioms large_slots
#print axioms medium_slots
end E1189.Joint.Plan
