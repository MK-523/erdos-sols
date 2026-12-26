import BlockCount

/-!
# A deterministic sum over block occupancies

The only modulus choices made by the census are initial segments of the
ordered blocks. Its weight counts all sets with the same occupancy vector.
The identity applies to any statistic invariant under blockwise bijections.
-/

noncomputable section
namespace E1189.BlockCount
open Finset

/-- The first r elements of a block in increasing order. -/
def firstIn (B : Finset ℕ) (r : ℕ) := ((B.sort (· ≤ ·)).take r).toFinset

theorem firstIn_mem {B : Finset ℕ} {r : ℕ} (hr : r ≤ B.card) :
    firstIn B r ∈ B.powersetCard r := by
  rw [firstIn, mem_powersetCard]
  constructor
  · intro x hx
    exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · have nd := (sort_nodup B (· ≤ ·)).sublist (List.take_sublist r _)
    rw [List.toFinset_card_of_nodup nd, List.length_take, length_sort, min_eq_left hr]

section
variable {ι : Type} [Fintype ι]

/-- Choose the canonical set having the specified occupancy of each block. -/
def representative (D : ι → Finset ℕ) (r : ι → ℕ) :=
  univ.biUnion fun i => firstIn (D i) (r i)

open scoped Classical in
theorem representative_mem {D : ι → Finset ℕ} {r : ι → ℕ}
    (hr : ∀ i, r i ≤ (D i).card) : representative D r ∈ family D r :=
  mem_image.mpr ⟨fun i => firstIn (D i) (r i),
    Fintype.mem_piFinset.mpr (fun i => firstIn_mem (hr i)), rfl⟩

variable [DecidableEq ι]

/-- Capacity-bounded count vectors of total size n. -/
def histograms (D : ι → Finset ℕ) (n : ℕ) :=
  (Fintype.piFinset fun i => range ((D i).card + 1)).filter fun r => (∑ i, r i) = n

theorem mem_histograms {D : ι → Finset ℕ} {r : ι → ℕ} {n : ℕ} :
    r ∈ histograms D n ↔ (∀ i, r i ≤ (D i).card) ∧ (∑ i, r i) = n := by
  simp only [histograms,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

end

variable {K : Type} [DecidableEq K]

/-- Partition V by the keys actually present, so K may be infinite. -/
def classes (V : Finset ℕ) (key : ℕ → K) (i : ↥(V.image key)) : Finset ℕ :=
  V.filter fun d => key d = i.val

theorem classes_disjoint (V : Finset ℕ) (key : ℕ → K) :
    ∀ i j, i ≠ j → Disjoint (classes V key i) (classes V key j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

theorem classes_union (V : Finset ℕ) (key : ℕ → K) :
    univ.biUnion (classes V key) = V := by
  ext d
  constructor
  · intro h
    obtain ⟨_,_,hd⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hd).1
  intro hd
  exact mem_biUnion.mpr ⟨⟨key d,mem_image_of_mem key hd⟩,mem_univ _,mem_filter.mpr ⟨hd,rfl⟩⟩

/-- Compute one statistic per count vector and weight by its multiplicity. -/
def census (V : Finset ℕ) (key : ℕ → K) (n : ℕ) (w : Finset ℕ → ℕ) : ℕ :=
  let D := classes V key
  ∑ r ∈ histograms D n,
    (∏ i, (D i).card.choose (r i)) * w (representative D r)

variable {V : Finset ℕ} {key : ℕ → K} {n : ℕ}

theorem class_size {r : ↥(V.image key) → ℕ}
    (hr : r ∈ histograms (classes V key) n) {S : Finset ℕ}
    (hs : S ∈ family (classes V key) r) : S ∈ V.powersetCard n := by
  have hd := classes_disjoint V key
  have h := ((mem hd).mp hs).1
  rw [classes_union] at h
  exact mem_powersetCard.mpr ⟨h,(size hd hs).trans (mem_histograms.mp hr).2⟩

theorem key_partition (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    (histograms (classes V key) n).biUnion (family (classes V key)) = V.powersetCard n := by
  ext S
  constructor
  · intro hs
    obtain ⟨_,hr,h⟩ := mem_biUnion.mp hs
    exact class_size hr h
  intro hs
  obtain ⟨hv,hc⟩ := mem_powersetCard.mp hs
  let D := classes V key
  let r := fun i => (S ∩ D i).card
  have hd := classes_disjoint V key
  have hf : S ∈ family D r := (mem hd).mpr ⟨by rw [classes_union]; exact hv, fun _ => rfl⟩
  have hr : r ∈ histograms D n := mem_histograms.mpr
    ⟨fun _ => card_le_card inter_subset_right,(size hd hf).symm.trans hc⟩
  exact mem_biUnion.mpr ⟨r,hr,hf⟩

theorem key_partition_disjoint (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    (↑(histograms (classes V key) n) : Set _).PairwiseDisjoint (family (classes V key)) := by
  intro r _ s _ ne
  apply disjoint_left.mpr
  intro S hr hs
  have hd := classes_disjoint V key
  exact ne (funext fun i => (((mem hd).mp hr).2 i).symm.trans (((mem hd).mp hs).2 i))

theorem census_eq (V : Finset ℕ) (key : ℕ → K) (n : ℕ) (w : Finset ℕ → ℕ)
    (hw : ∀ S ∈ V.powersetCard n, ∀ T ∈ V.powersetCard n, ∀ f : ↥S ≃ ↥T,
      (∀ x : ↥S, key x.val = key (f x).val) → w S = w T) :
    census V key n w = ∑ S ∈ V.powersetCard n, w S := by
  rw [← key_partition V key n, sum_biUnion (key_partition_disjoint V key n)]
  unfold census
  apply sum_congr rfl
  intro r hr
  let D := classes V key
  have hd := classes_disjoint V key
  have hm : representative D r ∈ family D r :=
    representative_mem (mem_histograms.mp hr).1
  have hrep := class_size hr hm
  calc
    _ = ∑ _ ∈ family D r, w (representative D r) := by
      rw [sum_const,smul_eq_mul,card D r hd]
    _ = _ := by
      apply sum_congr rfl
      intro T ht
      obtain ⟨f,hf⟩ := match_sets hd hm ht
      apply hw _ hrep T (class_size hr ht) f
      intro x
      have hx := (mem_powersetCard.mp hrep).1 x.property
      let i : ↥(V.image key) := ⟨key x.val,mem_image_of_mem key hx⟩
      exact (mem_filter.mp (hf x i (mem_filter.mpr ⟨hx,rfl⟩))).2.symm

#print axioms key_partition
#print axioms census_eq
end E1189.BlockCount
