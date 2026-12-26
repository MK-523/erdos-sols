import Structure1189

/-! Split a sum over sets according to the number of moduli in one part
of a disjoint partition. The inverse to joining the two sets consists of
intersecting with the two parts. -/
namespace E1189.Grouped
open Finset

private theorem split_left {X Y L S : Finset ℕ} (dis : Disjoint X Y)
    (hl : L ⊆ X) (hs : S ⊆ Y) : (L ∪ S) ∩ X = L := by
  rw [union_inter_distrib_right,inter_eq_left.mpr hl,
    disjoint_iff_inter_eq_empty.mp (Disjoint.mono hs le_rfl dis.symm),union_empty]

theorem separate_sum {X Y V : Finset ℕ} (dis : Disjoint X Y) (h : X ∪ Y = V)
    (n : ℕ) (f : Finset ℕ → ℕ) :
    (∑ j ∈ range (n+1), ∑ L ∈ X.powersetCard j,
      ∑ S ∈ Y.powersetCard (n-j), f (L ∪ S)) = ∑ S ∈ V.powersetCard n, f S := by
  subst V
  have hr (S : Finset ℕ) (hs : S ∈ (X ∪ Y).powersetCard n) :
      (S ∩ X).card ∈ range (n+1) := by
    have hi : (S ∩ X).card ≤ S.card := card_le_card inter_subset_left
    exact mem_range.mpr (Nat.lt_succ_of_le (hi.trans_eq (mem_powersetCard.mp hs).2))
  rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ X).card) hr f]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have join (S : Finset ℕ) (hs : S ∈ (X ∪ Y).powersetCard n) : S ∩ X ∪ S ∩ Y = S := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powersetCard.mp hs).1]
  rw [← sum_product _ _ (fun z => f (z.1 ∪ z.2))]
  refine sum_bij' (fun z _ => z.1 ∪ z.2) (fun S _ => (S ∩ X, S ∩ Y)) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨L,S⟩ hz
    obtain ⟨hl,cl⟩ := mem_powersetCard.mp (mem_product.mp hz).1
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp (mem_product.mp hz).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hl.trans subset_union_left)
      (hs.trans subset_union_right),?_⟩,?_⟩
    · change (L ∪ S).card = n
      rw [card_union_of_disjoint (Disjoint.mono hl hs dis),cl,cs,Nat.add_sub_of_le hj']
    · exact (congrArg Finset.card (split_left dis hl hs)).trans cl
  · intro S hS
    obtain ⟨hs,hl⟩ := mem_filter.mp hS
    have e := congrArg Finset.card (join S hs)
    have d : Disjoint (S ∩ X) (S ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right dis
    rw [card_union_of_disjoint d,hl,(mem_powersetCard.mp hs).2] at e
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hl⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,?_⟩⟩
    change (S ∩ Y).card = n - j
    omega
  · rintro ⟨L,S⟩ hz
    have hl := (mem_powersetCard.mp (mem_product.mp hz).1).1
    have hs := (mem_powersetCard.mp (mem_product.mp hz).2).1
    apply Prod.ext
    · exact split_left dis hl hs
    · simpa only [union_comm] using split_left dis.symm hs hl
  exact fun S hS => join S (mem_filter.mp hS).1

#print axioms separate_sum
end E1189.Grouped
