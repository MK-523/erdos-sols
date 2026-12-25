import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! # Live large selectors
A slot is tested when at most one prime is eligible at this slot
over the entire set of gate values. -/
noncomputable section
namespace E1189.SharpSlots
open Finset
open scoped Classical
variable {S Q G : Type} [Fintype S] [Fintype Q]

structure Local (S Q G : Type) [Fintype S] [Fintype Q] where
  eligible : S → G → Q → Prop
  pos : 0 < Fintype.card Q
  slots : Fintype.card Q ≤ Fintype.card S
  unique : ∀ {s g t h q}, eligible s g q → eligible t h q → s = t ∧ g = h

namespace Local
variable (A : Local S Q G)

def good (s : S) := ∀ g h p q, A.eligible s g p → A.eligible s h q → p = q
def activates (s : S) (g : G) := ∃ q, A.eligible s g q

theorem only (s : {s // A.good s}) (g h : G)
    (a : A.activates s g) (b : A.activates s h) : g = h := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  obtain rfl := s.property g h p q hp hq
  exact (A.unique hp hq).2

theorem biject (h : ∀ s, ∃ g, A.activates s g) :
    ∃ f : S ≃ Q, ∀ s g q, A.eligible s g q → f s = q := by
  unfold activates at h
  choose g p hp using h
  have inj : Function.Injective p := fun s t e =>
    (A.unique (hp s) (show A.eligible t (g t) (p s) by rw [e]; exact hp t)).1
  have sur : Function.Surjective p := by
    have full : univ.image p = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injective _ inj,card_univ,card_univ]
      exact A.slots
    intro q
    have mem : q ∈ univ.image p := full.symm ▸ mem_univ q
    obtain ⟨s,_,hit⟩ := mem_image.mp mem
    exact ⟨s,hit⟩
  refine ⟨Equiv.ofBijective p ⟨inj,sur⟩,fun s v q hq => ?_⟩
  obtain ⟨t,rfl⟩ := sur q
  exact congrArg p (A.unique hq (hp t)).1

theorem all_good (h : ∀ s, ∃ g, A.activates s g) : ∀ s, A.good s := by
  obtain ⟨f,hf⟩ := A.biject h
  exact fun s a b p q hp hq => (hf s a p hp).symm.trans (hf s b q hq)

theorem testable : Nonempty {s // A.good s} := by
  by_cases h : ∀ s, ∃ g, A.activates s g
  · obtain ⟨s⟩ := Fintype.card_pos_iff.mp (A.pos.trans_le A.slots)
    exact ⟨s,A.all_good h s⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun g _ p _ hp _ => (hs g ⟨p,hp⟩).elim⟩

theorem rigid (a : G) (uniform : ∀ s, A.good s → ∀ h, A.activates s h ↔ h = a) :
    ∃ f : S ≃ Q, ∀ s g q, A.eligible s g q ↔ g = a ∧ f s = q := by
  have h : ∀ s, ∃ g, A.activates s g := by
    intro s
    by_contra! bad
    have ok : A.good s := fun g _ p _ hp _ => (bad g ⟨p,hp⟩).elim
    exact bad a ((uniform s ok a).mpr rfl)
  obtain ⟨f,hf⟩ := A.biject h
  refine ⟨f,fun s g q => ?_⟩
  have eq := uniform s (A.all_good h s) g
  refine ⟨fun e => ⟨eq.mp ⟨q,e⟩,hf s g q e⟩,?_⟩
  rintro ⟨ga,fq⟩
  obtain ⟨r,hr⟩ := eq.mpr ga
  rwa [← fq,hf s g r hr]

#print axioms testable
#print axioms rigid
end Local
end E1189.SharpSlots
