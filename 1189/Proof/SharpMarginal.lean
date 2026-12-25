import SharpMarginalTail
import SharpTrial

/-! # Constructing the active trial from actual medium selector groups

One test family counts the rows on large tuples for the tail estimate.
The second family records on each active support the individual medium
groups used in its labels. Both use exactly the same finite probability law.
-/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
open SharpMoment SharpMoment.Test
set_option maxHeartbeats 2300000
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable (A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))

open Sharp
variable {P L : Type} [Fintype P] {F : Finset (Finset ℕ)} {R : ℕ} {x : ℚ}

structure Experiment (A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
    (P L : Type) [Fintype P] (F : Finset (Finset ℕ)) (R : ℕ) (x : ℚ) where
  rows : P → Test (Sigma Q) L W
  U : ℚ
  D : ℕ
  N : ℕ
  r : ℕ
  pos : 0 < x
  upos : 0 < U
  count : (Fintype.card P : ℚ) ≤ x
  large : x^6 ≤ U^r
  mult : ∀ p, Multiplicity (rows p).labels (rows p).supp N
  arity : ∀ p, ∀ i ∈ (rows p).labels, ((rows p).supp i).card ≤ D
  points : ∀ p, (rows p).Pointwise
  budget : (N:ℚ) * (1 + (r * D : ℕ) + (Fintype.card J:ℚ)*(5/4))^D ≤ U
  tests : Finset ℕ → Test J L (fun j => (A j).Space)
  live : Finset ℕ → Finset L
  pack : ∀ t ∈ F, (tests t).Pack (fun j => Fintype.card (Q j)) (R^(t.card-1)) x
  marks : ∀ t ∈ F, ∀ l ∈ (tests t).labels, ∀ j ∈ (tests t).supp l,
    ∃ (q : Q j) (v : W ⟨j,q⟩), ∀ y : (A j).Space, y.2 q ≠ v → (tests t).mark l j y = 0

namespace Experiment
variable {A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩)} (E : Experiment A P L F R x)

def trial : Trial J L (fun j => (A j).Space) F R x where
  n j := Fintype.card (Q j)
  f := groupLaw A
  nonneg j := (A j).law_nn
  norm j := (A j).law_norm
  tests := E.tests
  live := E.live
  pack := E.pack
  marginal := by
    intro t ht l hl j hj
    obtain ⟨q,v,h⟩ := E.marks t ht l hl j hj
    exact (A j).law_cap q v _ ((E.tests t).le_one l j) h
  good := good A E.rows E.U
  tail := tail A E.rows E.pos E.upos E.count E.large E.mult E.arity E.points E.budget

theorem bound {y : Joint A} (hy : y ∈ E.trial.good) (p : P) :
    (E.rows p).X (split A y).2 ≤ E.U ^ 2 :=
  good_bound A E.rows hy p

theorem free {y : Joint A} (hy : y ∈ E.trial.good) (j : J) (q : Q j) :
    (y j).2 q ∈ (A j).free (y j).1 q :=
  good_free A E.rows hy j q

/-- A participating prime has exactly one free value at some eligible slot.
No medium selector position can have been lost. -/
theorem force_slot {t : Finset ℕ} {l : L} {j : J} {q : Q j} {v : W ⟨j,q⟩}
    (intact : ¬ E.trial.Missing t l)
    (hj : j ∈ (E.tests t).supp l)
    (mark : ∀ y : (A j).Space, y.2 q ≠ v → (E.tests t).mark l j y = 0) :
    Fintype.card (S j) = Fintype.card (Q j) ∧
      ∃ s : S j, (A j).eligible s q ∧ ((A j).free s q).card = 1 := by
  have no : ¬ (Fintype.card (Q j) < Fintype.card (S j) ∨
      ∀ s, (A j).eligible s q → 2 ≤ ((A j).free s q).card) := by
    intro hit
    exact intact (Or.inr ⟨j,hj,(A j).law_loss q v _ ((E.tests t).le_one l j) mark hit⟩)
  obtain ⟨h,h'⟩ := not_or.mp no
  push Not at h'
  obtain ⟨s,hs,hsmall⟩ := h'
  refine ⟨le_antisymm (not_lt.mp h) (A j).slots, s,hs,?_⟩
  have := (A j).enough s q hs
  omega

#print axioms trial
#print axioms force_slot
end Experiment
end E1189.SharpMarginal
