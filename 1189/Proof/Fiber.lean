import FiberInjective
import FiberCount

/-! # Occupied outside products and their exact multiplicities -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
open Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] (d : Data I P Q)

variable (large : ∀ j, 1 < d.width j)
    (cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j))
include large cop

theorem fiber_count (b : d.Block) :
    (labels d.outsideProduct (d.blockProduct b)).card = d.blockSize b := by
  rw [← d.block_size]
  congr 1
  ext l
  simp only [blockLabels,mem_filter,mem_univ,true_and,in_labels,d.outside_of,
    (d.block_inj large cop).eq_iff]

theorem row_iff (r : ℕ) :
    r ∈ rows d.outsideProduct ↔ ∃ b, 0 < d.blockSize b ∧ d.blockProduct b = r := by
  constructor
  · intro h
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    refine ⟨d.blockOf l,?_,(d.outside_of l).symm⟩
    rw [← d.fiber_count large cop,card_pos]
    exact ⟨l,in_labels.mpr (d.outside_of l)⟩
  · rintro ⟨b,h,rfl⟩
    rw [← d.fiber_count large cop,card_pos] at h
    obtain ⟨l,hl⟩ := h
    exact mem_image.mpr ⟨l,mem_univ _,in_labels.mp hl⟩

theorem rows_eq :
    rows d.outsideProduct =
    (univ.filter (fun b => 0 < d.blockSize b)).image d.blockProduct := by
  ext r
  simp [d.row_iff large cop]

#print axioms fiber_count
#print axioms row_iff
#print axioms rows_eq
end E1189.Construct.Data
