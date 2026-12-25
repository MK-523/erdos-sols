import SharpSlots
import SharpOrientation

namespace E1189.SharpSlots
open Finset
set_option maxHeartbeats 1800000

theorem classification {I : Type} [Fintype I] [DecidableEq I]
    {G S Q : I → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (S i)] [∀ i, Fintype (Q i)]
    (A : ∀ i, Local (S i) (Q i) (G i)) (hG : ∀ i, 2 ≤ Fintype.card (G i))
    (B : Finset (∀ i, G i)) (size : B.card ≤ ∏ i, (Fintype.card (G i) - 1))
    (avoid : ∀ (s : ∀ i, S i) (g : ∀ i, G i), (∀ i, (A i).good (s i)) →
      (∀ i, ¬(A i).activates (s i) (g i)) → g ∈ B) :
    ∃ (a : ∀ i, G i) (f : ∀ i, S i ≃ Q i),
      (∀ i s g q, (A i).eligible s g q ↔ g = a i ∧ f i s = q) ∧
      (∀ g, g ∈ B ↔ ∀ i, g i ≠ a i) ∧ B.card = ∏ i, (Fintype.card (G i) - 1) := by
  classical
  let T := fun i => {s : S i // (A i).good s}
  let : ∀ i, Nonempty (T i) := fun i => (A i).testable
  obtain ⟨a,ha⟩ := Sharp.orientation (S:=T) hG
    (fun i s h => (A i).activates s.val h) (fun i => (A i).only) B size
    (fun s g h => avoid (fun i => (s i).val) g (fun i => (s i).property) h)
  choose f hf using fun i =>
    (A i).rigid (a i) (fun s good g => ha i ⟨s,good⟩ g)
  let C := Fintype.piFinset (fun i => (univ : Finset (G i)).erase (a i))
  have cc : C.card = ∏ i, (Fintype.card (G i) - 1) := by
    unfold C
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => by rw [card_erase_of_mem (mem_univ _),card_univ]
  have mem (g : ∀ i, G i) : g ∈ C ↔ ∀ i, g i ≠ a i := by
    simp [C,Fintype.mem_piFinset]
  have sub : C ⊆ B := by
    intro g hg
    let s (i : I) := Classical.choice (show Nonempty (T i) from (A i).testable)
    apply avoid (fun i => (s i).val) g (fun i => (s i).property)
    exact fun i act => (mem g |>.mp hg) i ((ha i (s i) _).mp act)
  have eq := eq_of_subset_of_card_le sub (size.trans cc.symm.le)
  exact ⟨a,f,hf,fun g => eq ▸ mem g,eq ▸ cc⟩

#print axioms classification
end E1189.SharpSlots
