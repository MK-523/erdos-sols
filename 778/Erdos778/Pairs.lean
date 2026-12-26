import Erdos778.Relabel

/-! # Pairing certificates at Alice-to-move positions

Only two-cycles of the supplied function are used as certificates.
Other edges can be left unpaired. If the proposed reply is already taken,
any free edge serves as a substitute. -/
namespace Erdos778
open Finset

section Pairing
variable {E : Type} [DecidableEq E]

/-- No nontrivial two-cycle of f lies entirely in the red set. -/
def AvoidsPairs (f : E → E) (red : Finset E) : Prop :=
  ∀ x ∈ red, f x ≠ x → f (f x) = x → f x ∉ red

private theorem avoidsPairs_insert {f : E → E} {red : Finset E} {x : E}
    (h : AvoidsPairs f red) (hn : f x ∉ red) : AvoidsPairs f (insert x red) := by
  intro z hz hne hback hm
  rcases mem_insert.mp hz with heq | hz'
  · subst z
    exact hn ((mem_insert.mp hm).resolve_left hne)
  · rcases mem_insert.mp hm with heq | hm'
    · rw [heq] at hback
      apply hn
      rw [hback]
      exact hz'
    · exact h z hz' hne hback hm'

/-- Bob, playing second, can keep both ends of each certified pair
from belonging to Alice, even if the number of free cells is odd. -/
theorem force_avoidsPairs (f : E → E) {k : ℕ} {S : Finset E} (sz : S.card = k) :
    Force k false S (fun _ red => AvoidsPairs f red) := by
  induction k using Nat.strongRecOn generalizing S with
  | ind k ih =>
    cases k with
    | zero =>
      rw [Force]
      simp [AvoidsPairs]
    | succ k =>
      rw [Force]
      intro x hx
      have hsx : (S.erase x).card = k := by
        rw [card_erase_of_mem hx, sz, Nat.add_sub_cancel]
      cases k with
      | zero =>
        rw [Force]
        change AvoidsPairs f (insert x ∅)
        apply avoidsPairs_insert
        · simp [AvoidsPairs]
        · simp
      | succ j =>
        have reply : ∃ y ∈ S.erase x, f x ∉ (S.erase x).erase y := by
          by_cases hm : f x ∈ S.erase x
          · exact ⟨f x, hm, notMem_erase _ _⟩
          · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by omega)
            exact ⟨y,hy,fun h => hm (mem_erase.mp h).2⟩
        obtain ⟨y,hy,hn⟩ := reply
        rw [Force]
        refine ⟨y,hy,?_⟩
        have hsxy : ((S.erase x).erase y).card = j := by
          rw [card_erase_of_mem hy, hsx, Nat.add_sub_cancel]
        have h := ih j (by omega) (S := (S.erase x).erase y) hsxy
        refine adapt hsxy ?_ h
        intro blue red hu _ hsafe
        change AvoidsPairs f (insert x red)
        apply avoidsPairs_insert hsafe
        intro hm
        apply hn
        rw [← hu]
        exact mem_union.mpr (Or.inr hm)

end Pairing

/-- A family covering all cliques of size k+1 suffices. Every target
without a blue edge must contain a two-cycle among its nonred edges. -/
theorem pairs_leaf {n k : ℕ} {r b : Finset (Edge n)} {L : List (Finset (Edge n))}
    (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (cover : CoversCliques (k+1) L) (floor : k ≤ score b ∨ RamseyFloor n k)
    (f : Edge n → Edge n)
    (hits : ∀ T ∈ L, Disjoint T b →
      ∃ x ∈ T \ r, f x ∈ T \ r ∧ f x ≠ x ∧ f (f x) = x) :
    Defend r b false := by
  have free : Disjoint (remaining r b) (r ∪ b) := disjoint_sdiff.symm
  obtain ⟨fr,fb⟩ := disjoint_union_right.mp free
  unfold Defend
  refine adapt rfl ?_ (force_avoidsPairs f (S := remaining r b) rfl)
  intro blue red hu hd hsafe
  unfold remaining at fr fb hu
  rw [← hu] at fr fb
  have final : Disjoint (r ∪ red) (b ∪ blue) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨apart,(disjoint_union_left.mp fr).1.symm⟩,
       disjoint_union_right.mpr ⟨(disjoint_union_left.mp fb).2,hd.symm⟩⟩
  have blocked : ∀ T ∈ L, ¬ T ⊆ r ∪ red := by
    intro T hT hsub
    have live : Disjoint T b := by
      apply disjoint_left.mpr
      intro e he hb
      exact disjoint_left.mp final (hsub he) (mem_union.mpr (Or.inl hb))
    obtain ⟨x,hx,hy,hne,hback⟩ := hits T hT live
    have red_of_mem (e : Edge n) (he : e ∈ T \ r) : e ∈ red := by
      obtain ⟨hm,hn⟩ := mem_sdiff.mp he
      exact (mem_union.mp (hsub hm)).resolve_left hn
    exact hsafe x (red_of_mem x hx) hne hback (red_of_mem (f x) hy)
  have upper := score_of_blocked_targets cover blocked
  apply upper.trans
  rcases floor with hb | ramsey
  · exact hb.trans (score_mono subset_union_left)
  · have complete : (r ∪ red) ∪ (b ∪ blue) = boardEdges n := by
      calc
        _ = (r ∪ b) ∪ (blue ∪ red) := by ext; simp; grind
        _ = boardEdges n := by rw [hu]; exact union_sdiff_of_subset legal
    exact (ramsey _ _ complete final).resolve_left (Nat.not_lt_of_ge upper)

/-- Specialization with the same score threshold as nine_leaf. -/
theorem nine_pairs_leaf_k {r b : Finset (Edge 9)} {k : ℕ}
    (legal : r ∪ b ⊆ boardEdges 9) (apart : Disjoint r b)
    (floor : k = 3 ∨ k ≤ score b)
    (f : Edge 9 → Edge 9)
    (hits : ∀ T ∈ cliqueTargets 9 (k+1), Disjoint T b →
      ∃ x ∈ T \ r, f x ∈ T \ r ∧ f x ≠ x ∧ f (f x) = x) :
    Defend r b false := by
  refine pairs_leaf (k := k) legal apart (cliqueTargets_cover 9 (k+1)) ?_ f hits
  rcases floor with rfl | hb
  · exact Or.inr ramseyFloor9
  · exact Or.inl hb

/-- Specialization to all K4 targets on the nine-vertex board. -/
theorem nine_pairs_leaf {r b : Finset (Edge 9)}
    (legal : r ∪ b ⊆ boardEdges 9) (apart : Disjoint r b)
    (f : Edge 9 → Edge 9)
    (hits : ∀ T ∈ cliqueTargets 9 4, Disjoint T b →
      ∃ x ∈ T \ r, f x ∈ T \ r ∧ f x ≠ x ∧ f (f x) = x) :
    Defend r b false :=
  pairs_leaf (k := 3) legal apart (cliqueTargets_cover 9 4) (.inr ramseyFloor9) f hits

end Erdos778
