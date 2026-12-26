import AnchorInteger

/-!
# A rejection criterion from the selected prime-power digits

An irreducible family remains a cover after projecting its active rows onto
any nonempty collection of used digits. The other rows are avoidable.
This forces a large singleton group when all selected alphabets are large.
-/

namespace E1189.Barrier
open Finset
open scoped Classical

variable {A B : Finset Expanded.Digit} {b : ℕ} {S : Finset ℕ}

private theorem group_mono {α : Type} {J : ℕ → Finset α} {R : Finset ℕ}
    (sub : R ⊆ S) (i : α) : group J R i ⊆ group J S i := filter_subset_filter _ sub

theorem must_pivot (split : Split A B) (listed : ∀ d ∈ S, Listed A B d)
    (size : S.card < b*b) (hb : 0 < b) (rad : ∀ j, b ≤ alphabet A j)
    (act : ∃ d ∈ S, (support A d).Nonempty) (irr : Irred S) :
    ∃ i, alphabet A i - b < (group (support A) S i).card := by
  let inactive := S.filter fun d => support A d = ∅
  let active := S.filter fun d => (support A d).Nonempty
  have sub : active ⊆ S := filter_subset _ _
  have proper : inactive ⊂ S := by
    obtain ⟨d,hd,hn⟩ := act
    exact ⟨filter_subset _ _,fun h => hn.ne_empty (mem_filter.mp (h hd)).2⟩
  obtain ⟨a,ha⟩ := irr.2.1
  have avoid : ¬ ∀ z : ℤ, ∃ d ∈ inactive, z ≡ a d [ZMOD (d:ℤ)] :=
    fun h => irr.2.2 inactive proper ⟨a,h⟩
  obtain ⟨z,hz⟩ := not_forall.mp avoid
  let residues := fun d => read A split.left (a d)
  have projected (x : Word (alphabet A)) :
      ∃ d ∈ active, Match (support A d) (residues d) x := by
    obtain ⟨y,hy,hy'⟩ := split.write x (read B split.right z)
    obtain ⟨d,hd,hit⟩ := ha y
    obtain ⟨left,right⟩ := (split.match_iff (listed d hd) y (a d)).mp hit
    rw [hy] at left
    rw [hy'] at right
    refine ⟨d,mem_filter.mpr ⟨hd,nonempty_iff_ne_empty.mpr ?_⟩,left⟩
    intro empty
    exact hz ⟨d,mem_filter.mpr ⟨hd,empty⟩,
      (split.match_iff (listed d hd) z (a d)).mpr ⟨by simp [Match,empty],right⟩⟩
  obtain ⟨i,hi⟩ := many rad hb (support A) active ((card_le_card sub).trans_lt size)
    (fun _ h => (mem_filter.mp h).2) residues projected
  exact ⟨i,hi.trans_le (card_le_card (group_mono sub i))⟩

theorem no_pivot (split : Split A B) (listed : ∀ d ∈ S, Listed A B d)
    (size : S.card < b*b) (hb : 0 < b) (rad : ∀ j, b ≤ alphabet A j)
    (no : ∀ i, (group (support A) S i).card ≤ alphabet A i - b)
    (act : ∃ d ∈ S, (support A d).Nonempty) : ¬Irred S := by
  intro irr
  obtain ⟨i,hi⟩ := must_pivot split listed size hb rad act irr
  exact hi.not_ge (no i)

#print axioms must_pivot
#print axioms no_pivot
end E1189.Barrier
