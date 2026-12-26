import APDensity

/-! Local symmetric differences control the number of defective cells.
Only the actual values inside the specified cells are compared. -/

namespace Credit357
open Finset

def expected (d r a w : ℕ) : Finset ℕ :=
  (Icc (a+1) (a+w)).image (fun x => d*x+r)

def observed (S : ℕ → ℕ) (m d r a w : ℕ) : Finset ℕ :=
  values S m ∩ Icc (d*(a+1)+r) (d*(a+w)+r+d-1)

def edits (S : ℕ → ℕ) (m d r a w : ℕ) : Finset ℕ :=
  (expected d r a w \ observed S m d r a w) ∪
  (observed S m d r a w \ expected d r a w)

variable {S : ℕ → ℕ} {m n d r a w Q : ℕ}

/-- Each defective cell has either a missing left endpoint or an extra value
in its interior. Both kinds of edit recover the cell index by division. -/
theorem cellHoles_subset_edits (dp : 0 < d) :
    cellHoles (cleanCell S m d r) a (a+w) ⊆
      (edits S m d r a w).image (fun z => (z-r)/d) := by
  classical
  intro x hx
  rw [cellHoles, mem_filter] at hx
  obtain ⟨inRange,bad⟩ := hx
  by_cases left : d*x+r ∈ values S m
  · have extra : ∃ z ∈ Icc (d*x+r+1) (d*x+r+d-1), z ∈ values S m := by
      by_contra h
      exact bad ⟨left,fun z hz present => h ⟨z,hz,present⟩⟩
    obtain ⟨z,hz,present⟩ := extra
    obtain ⟨lo,hi⟩ := mem_Icc.mp hz
    have index : (z-r)/d = x := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]
        omega
      · rw [Nat.succ_mul, Nat.mul_comm x d]
        omega
    refine mem_image.mpr ⟨z,mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨?_,?_⟩)),index⟩
    · obtain ⟨lb,ub⟩ := mem_Icc.mp inRange
      have := Nat.mul_le_mul_left d lb
      have := Nat.mul_le_mul_left d ub
      exact mem_inter.mpr ⟨present,mem_Icc.mpr (by omega)⟩
    · intro expectedValue
      obtain ⟨y,_,eq⟩ := mem_image.mp expectedValue
      have iy : (z-r)/d = y := by
        rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ dp]
      have xy : x = y := index.symm.trans iy
      rw [← xy] at eq
      rw [← eq] at lo
      exact Nat.not_succ_le_self _ lo
  · refine mem_image.mpr ⟨d*x+r,mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨?_,?_⟩)),?_⟩
    · exact mem_image.mpr ⟨x,inRange,rfl⟩
    · exact fun h => left (mem_inter.mp h).1
    · rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ dp]

/-- Multiple edits within one cell count as a single defect. -/
theorem defects_le_edits (dp : 0 < d) :
    defects S m d r a w ≤ (edits S m d r a w).card :=
  (card_le_card (cellHoles_subset_edits dp)).trans card_image_le

/-- Quantitative stability under insertions and deletions in a progression. -/
theorem ap_many_edits (g : Increasing S m n) (rp : r < d) (qp : 1 ≤ Q)
    (reach : 2*a ≤ Q*w)
    (many : 2240*d*Q*((edits S m d r a w).card+1) ≤ w) :
    w*w ≤ 3200*d^2*Q*((edits S m d r a w).card+1)*(collisions S m).card := by
  have h : defects S m d r a w+1 ≤ (edits S m d r a w).card+1 :=
    Nat.succ_le_succ (defects_le_edits (by omega))
  have small := (Nat.mul_le_mul_left (2240*d*Q) h).trans many
  exact (ap_many g rp qp reach small).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

#print axioms cellHoles_subset_edits
#print axioms defects_le_edits
#print axioms ap_many_edits

end Credit357

