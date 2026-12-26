import PivotRows
import NoPivot
import Histogram
import SeparateSum

/-! A deterministic sum over occupancies. The sets with at most one selected
digit determine the grouping of all other rows and the early zero test. -/
noncomputable section
namespace E1189.Grouped
open Finset Expanded Barrier ArithmeticGap BlockCount
open scoped Classical
set_option maxHeartbeats 1000000

variable {A B : Finset Digit} {L S T V : Finset ℕ} {b n : ℕ}

def batch (A B : Finset Digit) (b : ℕ) (V L : Finset ℕ) (t : ℕ) : ℕ :=
  if 0 < t ∧ heavy A b L = ∅ then 0
  else census (moving A V) (key A B b L) t (fun S => score (L ∪ S))

theorem batch_eq (h : Data A B b V) (hL : L ⊆ fixed A V) {t : ℕ}
    (hc : L.card + t < b*b) :
    batch A B b V L t = ∑ S ∈ (moving A V).powersetCard t, score (L ∪ S) := by
  unfold batch
  split
  · rename_i he
    symm
    apply sum_eq_zero
    intro S hS
    obtain ⟨hS,card⟩ := mem_powersetCard.mp hS
    have sub := sub_rows hL hS
    have no : ¬Irred (L ∪ S) := by
      apply no_pivot h.split (fun d hd => h.listed d (sub hd)) _ h.hb h.rad
      · intro i
        rw [same_group hS]
        by_contra! hgt
        have hi : i ∈ heavy A b L := mem_filter.mpr ⟨mem_univ _,hgt⟩
        rw [he.2] at hi
        exact notMem_empty i hi
      · obtain ⟨d,hd⟩ := card_pos.mp (card.symm ▸ he.1 : 0 < S.card)
        exact ⟨d,mem_union_right _ hd,card_pos.mp (lt_trans zero_lt_one
          (mem_filter.mp (hS hd)).2)⟩
      · exact card_union_le _ _ |>.trans_lt (by rwa [card])
    rw [score_eq (fun d hd => h.valid d (sub hd)),if_neg no]
  · apply census_eq
    intro S hs T ht f hf
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp hs
    have ht := (mem_powersetCard.mp ht).1
    have eq := invariant h hL hs ht (by rwa [cs]) f hf
    rw [score_eq (fun d hd => h.valid d (sub_rows hL hs hd)),
      score_eq (fun d hd => h.valid d (sub_rows hL ht hd)),eq]

def formula (A B : Finset Digit) (b : ℕ) (V : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range (n+1), ∑ L ∈ (fixed A V).powersetCard j, batch A B b V L (n-j)

theorem partition (A : Finset Digit) (V : Finset ℕ) :
    fixed A V ∪ moving A V = V := by
  ext d
  simp only [fixed,moving,mem_union,mem_filter]
  by_cases hd : d ∈ V
  · simp only [hd,true_and,iff_true]; exact le_or_gt _ _
  simp [hd]

theorem formula_eq (h : Data A B b V) (hn : n < b*b) :
    formula A B b V n = ((V.powersetCard n).filter Irred).card := by
  have dis : Disjoint (fixed A V) (moving A V) := separate (Subset.refl _) (Subset.refl _)
  have eq : formula A B b V n = ∑ S ∈ V.powersetCard n, score S := by
    rw [← separate_sum dis (partition A V),formula]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro L hL
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hL
    exact batch_eq h sub (by have := mem_range.mp hj; omega)
  rw [eq]
  have hc : ((V.powersetCard n).filter Irred).card = ∑ _S ∈ (V.powersetCard n).filter Irred, (1:ℕ) := by simp
  rw [hc,sum_filter]
  apply sum_congr rfl
  intro S hs
  exact score_eq (fun d hd => h.valid d ((mem_powersetCard.mp hs).1 hd))

#print axioms batch_eq
#print axioms formula_eq
end E1189.Grouped

