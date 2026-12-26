import Erdos778.Game

/-! # A test for an opening with a guaranteed payoff -/
namespace Erdos778
open Finset
variable {E : Type} [DecidableEq E]

/-- On the board after the proposed opening, every possible first reply
can be included on the responder's side of a partition with *both* guarantees. -/
theorem reply_test {H : Finset E} {P : Goal E} (hp : Favorable P)
    (h : Force H.card false H P) {f : E} (hf : f ∈ H) :
    ∃ a b, a ∪ b = H ∧ Disjoint a b ∧ f ∈ b ∧
      a.card ≤ b.card ∧ b.card ≤ a.card+1 ∧ P a b ∧ P b a := by
  let k := (H.erase f).card
  have hs : H.card = k+1 := by
    unfold k
    rw [card_erase_of_mem hf]
    have := card_pos.mpr (show H.Nonempty from ⟨f,hf⟩)
    omega
  rw [hs] at h
  have h' := reserve (S := H.erase f) (x := f) (k := k) rfl (by simp) hp
    (by rw [insert_erase hf]; exact h)
  rw [Force] at h
  obtain ⟨a,b,u,d,s,t,p,q⟩ := meet rfl (h f hf) h'
  have h0 := notMem_erase f H
  rw [← u] at h0
  simp only [mem_union, not_or] at h0
  refine ⟨a,insert f b,?_,?_,mem_insert_self ..,?_,?_,p,q⟩
  · rw [union_comm,insert_union,union_comm b a,u,insert_erase hf]
  · exact disjoint_insert_right.mpr ⟨h0.1,d⟩
  · rw [card_insert_of_notMem h0.2]; omega
  · rw [card_insert_of_notMem h0.2]; omega

/-- For an increasing score that changes by at most one per cell, the
opening player cannot guarantee a final margin greater than one. -/
theorem no_margin_two (S : Finset E) (v : Finset E → ℕ)
    (mono : ∀ ⦃a b⦄, a ⊆ b → v a ≤ v b)
    (step : ∀ e a, v (insert e a) ≤ v a + 1) :
    ¬ Force S.card true S (fun a b => v b + 1 < v a) := by
  generalize he : S.card = k
  cases k with
  | zero => simp [Force]
  | succ k =>
    rw [Force]
    rintro ⟨e,he',h⟩
    have hs : (S.erase e).card = k := by rw [card_erase_of_mem he',he]; omega
    have hf : Favorable (takeL (fun a b => v b + 1 < v a) e) := by
      intro a b c d hac hdb h
      unfold takeL at *
      have := mono (insert_subset_insert e hac)
      have := mono hdb
      omega
    obtain ⟨a,b,_,_,_,_,ha,hb⟩ := meet hs (steal hs hf h) h
    unfold takeL at ha hb
    have := step e a
    have := step e b
    omega

end Erdos778

