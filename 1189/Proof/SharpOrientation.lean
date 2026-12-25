import SharpMoment

/-! # A common activating gate value

The union over all independent slot selections of their avoiding products
is the product of the coordinatewise unions. Its cardinality therefore
exceeds the permitted budget if any group lacks a common activating value.
-/
namespace E1189.Sharp
open Finset
set_option maxHeartbeats 1200000

theorem orientation {I : Type} [Fintype I] [DecidableEq I] {G S : I → Type}
    [∀ i, Fintype (G i)] [∀ i, Nonempty (S i)]
    (hG : ∀ i, 2 ≤ Fintype.card (G i))
    (active : ∀ i, S i → G i → Prop)
    (uniq : ∀ i s g h, active i s g → active i s h → g = h)
    (B : Finset (∀ i, G i))
    (size : B.card ≤ ∏ i, (Fintype.card (G i) - 1))
    (avoid : ∀ (s : ∀ i, S i) (g : ∀ i, G i), (∀ i, ¬active i (s i) (g i)) → g ∈ B) :
    ∃ g : ∀ i, G i, ∀ i s h, active i s h ↔ h = g i := by
  classical
  let A := fun i => univ.filter (fun g : G i => ∀ s, active i s g)
  let C := fun i => (A i)ᶜ
  have one (i : I) : (A i).card ≤ 1 := by
    obtain ⟨s⟩ := (inferInstance : Nonempty (S i))
    exact card_le_one.mpr (fun g hg h hh =>
      uniq i s g h ((mem_filter.mp hg).2 s) ((mem_filter.mp hh).2 s))
  have sub : Fintype.piFinset C ⊆ B := by
    intro g hg
    have esc (i : I) : ∃ s, ¬active i s (g i) := by
      by_contra! all
      have h := Fintype.mem_piFinset.mp hg i
      exact mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,all⟩)
    choose s hs using esc
    exact avoid s g hs
  have cap := (card_le_card sub).trans size
  rw [Fintype.card_piFinset] at cap
  have floor (i : I) (_ : i ∈ univ) : Fintype.card (G i) - 1 ≤ (C i).card := by
    rw [show C i = (A i)ᶜ from rfl,card_compl]
    exact Nat.sub_le_sub_left (one i) _
  have pos (i : I) (_ : i ∈ univ) : 0 < Fintype.card (G i) - 1 := by
    have := hG i
    omega
  have common (i : I) : ∃ g : G i, ∀ s, active i s g := by
    have h : (A i).Nonempty := by
      by_contra empty
      have big : Fintype.card (G i) - 1 < (C i).card := by
        rw [show C i = (A i)ᶜ from rfl,card_compl,not_nonempty_iff_eq_empty.mp empty,card_empty]
        have := hG i
        omega
      exact cap.not_gt (prod_lt_prod pos floor ⟨i,mem_univ _,big⟩)
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(mem_filter.mp hg).2⟩
  choose g hg using common
  refine ⟨g,fun i s h => ⟨fun a => uniq i s h (g i) a (hg i s),?_⟩⟩
  rintro rfl
  exact hg i s

#print axioms orientation
end E1189.Sharp
