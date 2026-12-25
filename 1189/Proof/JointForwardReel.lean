import JointReel

/-! # Assigning all single and ordinary trigger values without repetition -/
noncomputable section
namespace E1189.Joint.Reel
open Finset
open scoped Classical

variable {K : Type} {n v a : ℕ} (L : Reel K n v a)

def alphabet : (L.Label ⊕ Fin v) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Fintype.card_fin]
    exact L.size)

def unused : Fin v ↪ Fin n where
  toFun t := L.alphabet (.inr t)
  inj' _ _ eq := Sum.inr.inj (L.alphabet.injective eq)

def value (l : L.Label) := L.alphabet (.inl l)

theorem separate (t : Fin v) (l : L.Label) : L.unused t ≠ L.value l := by
  intro h
  nomatch L.alphabet.injective h

theorem partition (z : Fin n) : (∃ t, L.unused t = z) ∨ ∃ l, L.value l = z := by
  obtain ⟨l|t,eq⟩ := L.alphabet.surjective z
  · exact Or.inr ⟨l,eq⟩
  exact Or.inl ⟨t,eq⟩

theorem forward :
    ∃ spare : Fin v ↪ Fin n, ∃ hit : L.Label → Fin n, ∀ z : Fin n,
      (∃ t : Fin v, spare t = z) ∨ ∃ l, hit l = z :=
  ⟨L.unused,L.value,L.partition⟩

#print axioms separate
#print axioms forward
end E1189.Joint.Reel
