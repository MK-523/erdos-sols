import SharpLargeBlock
noncomputable section
namespace E1189.SharpSlots
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
variable {I : Type} [Fintype I] [DecidableEq I]
  {G S Q : I → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (S i)] [∀ i, Fintype (Q i)]
  [∀ i, DecidableEq (Q i)] {R : ℕ}

variable (A : ∀ i, Block (S i) (Q i) (G i) R)
    (E : (∀ i, G i) → ∀ i q, Finset ((A i).W q))

def space (s : ∀ i, S i) (g : ∀ i, G i) (j : Σ i, Q i) :=
  ↥((A j.1).values (s j.1) (g j.1) j.2 (E g j.1 j.2))

instance spaceFintype (s : ∀ i, S i) (g : ∀ i, G i) (j : Σ i, Q i) :
    Fintype (space A E s g j) := by unfold space; infer_instance

theorem selectors
    (hG : ∀ i, 2 ≤ Fintype.card (G i))
    (B : Finset (∀ i, G i)) (size : B.card ≤ ∏ i, (Fintype.card (G i) - 1))
    (few : ∀ g i q, 3*(E g i q).card < 3*R + (A i).a q)
    (passing : ∀ (s : ∀ i, S i) (g : ∀ i, G i), (∀ i, (A i).localData.good (s i)) →
      (∀ i, ¬(A i).localData.activates (s i) (g i)) → g ∉ B →
      Nonempty (Test (space A E s g))) :
    ∃ (a : ∀ i, G i) (f : ∀ i, S i ≃ Q i),
      (∀ i s g q, ((A i).rows q).eligible ((A i).pattern (s,g)) ↔
        g = a i ∧ f i s = q) ∧
      (∀ g, g ∈ B ↔ ∀ i, g i ≠ a i) ∧ B.card = ∏ i, (Fintype.card (G i) - 1) := by
  apply classification (fun i => (A i).localData) hG B size
  intro s g good empty
  by_contra out
  obtain ⟨t⟩ := passing s g good empty out
  apply t.impossible
  rintro ⟨i,q⟩
  obtain ⟨v,hv⟩ := (A i).enough (s i) (g i) q (E g i q) (empty i) (few g i q)
  exact ⟨v,hv⟩

#print axioms selectors
#print axioms Test.impossible
#print axioms Block.enough
end E1189.SharpSlots
