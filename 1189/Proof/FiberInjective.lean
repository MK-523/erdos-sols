import FiberBase

/-! # Different rows involve different sets of axes -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
open Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] (d : Data I P Q)

private def endpoints : d.Block → Option (d.Index × d.Index)
  | .inl _ => none
  | .inr (.inl i) => some (d.selIx i 0, d.selIx i 1)
  | .inr (.inr (.inl b)) => some (d.medIx b,d.medIx b)
  | .inr (.inr (.inr (.inl a))) => some (d.bigIx a,d.bigIx a)
  | .inr (.inr (.inr (.inr (.inl (a,j))))) => some (d.bigIx a,d.trigIx a j)
  | .inr (.inr (.inr (.inr (.inr (.inl (a,b)))))) => some (d.bigIx a,d.medIx b)
  | .inr (.inr (.inr (.inr (.inr (.inr u))))) => some (d.bigIx u.val.1,d.bigIx u.val.2)

private def contains (s : Finset d.Index) : Option (d.Index × d.Index) → Prop
  | none => True
  | some (i,j) => i ∈ s ∧ j ∈ s

private theorem contained (b : d.Block) : d.contains (d.blockSupp b) (d.endpoints b) := by
  rcases b with _|i|x|a|⟨a,j⟩|⟨a,x⟩|u <;>
    simp [contains,endpoints,blockSupp,selIx]

private theorem trig_ne_big (a b : P) (j : Option (Fin 20)) : d.trigIx a j ≠
    .inr (.inr (.inr b)) := by
  cases j <;> simp [trigIx,gateIx,selIx]

private theorem trig_ne_med (a : P) (b : Q) (j : Option (Fin 20)) : d.trigIx a j ≠
    .inr (.inr (.inl b)) := by
  cases j <;> simp [trigIx,gateIx,selIx]

private theorem trig_eq (a b : P) (j k : Option (Fin 20)) :
    d.trigIx a j = d.trigIx b k ↔ d.group a = d.group b ∧ j = k := by
  cases j <;> cases k <;> simp [trigIx,gateIx,selIx]

theorem blockSupp_inj : Function.Injective d.blockSupp := by
  intro b c h
  have h₁ := d.contained b
  have h₂ := d.contained c
  rw [h] at h₁
  rw [← h] at h₂
  have e₃ := fun a b j => (d.trig_ne_big a b j).symm
  have e₄ := fun a b j => (d.trig_ne_med a b j).symm
  clear h
  rcases b with _|i|x|a|⟨a,j⟩|⟨a,x⟩|⟨⟨a,b⟩,hab,hg⟩ <;>
    rcases c with _|i'|y|a'|⟨a',k⟩|⟨a',y⟩|⟨⟨a',b'⟩,hab',hg'⟩ <;>
    simp [contains,endpoints,blockSupp,selIx,gateIx,medIx,bigIx,trig_eq,
      trig_ne_big,trig_ne_med,e₃,e₄] at h₁ h₂ ⊢
  all_goals try assumption
  · exact hab'.ne (h₂.1.trans h₂.2.symm)
  · exact ⟨h₁.1,h₁.2.2⟩
  · exact hab.ne (h₁.1.trans h₁.2.symm)
  · change a < b at hab
    change a' < b' at hab'
    rcases h₁ with ⟨rfl|rfl,rfl|rfl⟩
    · exact (lt_irrefl _ hab).elim
    · exact ⟨rfl,rfl⟩
    · exact (not_lt_of_ge hab.le hab').elim
    · exact (lt_irrefl _ hab).elim

theorem block_inj (large : ∀ j, 1 < d.width j)
    (cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)) :
    Function.Injective d.blockProduct := by
  intro b c h
  exact d.blockSupp_inj (d.prod_injective large cop h)

#print axioms block_inj
end E1189.Construct.Data
