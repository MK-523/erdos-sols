import Histogram

/-!
# Restricting the census to records found by a candidate generator

The generator may omit sets of weight zero. Duplicate occupancy vectors
are removed before any representative is evaluated. Multiplicities still
refer to the full blocks of V.
-/
noncomputable section
namespace E1189.BlockCount
open Finset
variable {K : Type} [DecidableEq K]

def record (V : Finset ℕ) (key : ℕ → K) (S : Finset ℕ) : ↥(V.image key) → ℕ :=
  fun i => (S ∩ classes V key i).card

def sparseCensus (V : Finset ℕ) (key : ℕ → K) (F : Finset (Finset ℕ))
    (w : Finset ℕ → ℕ) : ℕ :=
  let D := classes V key
  ∑ r ∈ F.image (record V key),
    (∏ i, (D i).card.choose (r i)) * w (representative D r)

theorem record_of_mem {V S : Finset ℕ} {key : ℕ → K} {r : ↥(V.image key) → ℕ}
    (hs : S ∈ family (classes V key) r) : record V key S = r :=
  funext ((mem (classes_disjoint V key)).mp hs).2

theorem record_mem {V S : Finset ℕ} (key : ℕ → K) {n : ℕ} (hs : S ∈ V.powersetCard n) :
    record V key S ∈ histograms (classes V key) n := by
  rw [← key_partition V key n] at hs
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp hs
  rwa [record_of_mem h]

theorem sparseCensus_eq (V : Finset ℕ) (key : ℕ → K) (n : ℕ)
    (F : Finset (Finset ℕ)) (w : Finset ℕ → ℕ)
    (hF : F ⊆ V.powersetCard n)
    (hs : ∀ S ∈ V.powersetCard n, w S ≠ 0 → S ∈ F)
    (hw : ∀ S ∈ V.powersetCard n, ∀ T ∈ V.powersetCard n, ∀ f : ↥S ≃ ↥T,
      (∀ x : ↥S, key x.val = key (f x).val) → w S = w T) :
    sparseCensus V key F w = ∑ S ∈ V.powersetCard n, w S := by
  rw [← census_eq V key n w hw]
  unfold sparseCensus census
  apply sum_subset
  · intro r hr
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hr
    exact record_mem key (hF hS)
  intro r hr absent
  have hm := representative_mem (mem_histograms.mp hr).1
  have hz : w (representative (classes V key) r) = 0 := by
    by_contra ne
    exact absent (mem_image.mpr ⟨_,hs _ (class_size hr hm) ne,record_of_mem hm⟩)
  rw [hz,mul_zero]

#print axioms sparseCensus_eq
end E1189.BlockCount
