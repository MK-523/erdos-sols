import Mathlib.Combinatorics.Hall.Finite
import Density

/-!
# Hall's condition on arbitrary sets of prime-power slots

Each digit of radix p contributes p−1 slots.  An arbitrary nonempty
collection of slots has more incident moduli than slots.  First we
derive a partial matching for any putative failure of this condition.
-/
noncomputable section
namespace E1189.Expanded
open Finset
open scoped Classical
set_option maxHeartbeats 1500000



variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- Pick the set of slots of least excess and assign its incident moduli
injectively to those slots. The incidence relation need not be regular. -/
theorem orient (links : X → Finset Y) (V : Finset X)
    (ne : V.Nonempty) (deficit : (V.biUnion links).card ≤ V.card) :
    ∃ U : Finset X, U ⊆ V ∧ U.Nonempty ∧
    ∃ f : ↥(U.biUnion links) → X, Function.Injective f ∧ ∀ y, f y ∈ U ∧ y.val ∈ links (f y) := by
  let excess (A : Finset X) := ((A.biUnion links).card : ℤ) - A.card
  let subs := V.powerset.filter fun T => T.Nonempty
  have vm : V ∈ subs := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl V),ne⟩
  obtain ⟨U,hu,win⟩ := exists_min_image subs excess ⟨V,vm⟩
  obtain ⟨sub,une⟩ := mem_filter.mp hu
  have uv := mem_powerset.mp sub
  let T := U.biUnion links
  have lo : excess U ≤ 0 := (win V vm).trans (by unfold excess; omega)
  have least (W : Finset X) (hw : W ⊆ U) : excess U ≤ excess W := by
    rcases W.eq_empty_or_nonempty with rfl|hne
    · simpa [excess] using lo
    · exact win W (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans uv),hne⟩)
  let opts (y : ↥T) := U.filter (fun i => y.val ∈ links i)
  have hall (A : Finset ↥T) : A.card ≤ (A.biUnion opts).card := by
    let N := A.biUnion opts
    let W := U \ N
    let B := A.image Subtype.val
    have nsub : N ⊆ U := by
      intro i hi
      obtain ⟨y,hy,iy⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp iy).1
    have bsub : B ⊆ T := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact z.property
    have avoided : W.biUnion links ⊆ T \ B := by
      intro y hy
      obtain ⟨z,hz,zy⟩ := mem_biUnion.mp hy
      obtain ⟨zu,zn⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,zu,zy⟩,?_⟩
      intro yb
      obtain ⟨r,hr,rfl⟩ := mem_image.mp yb
      exact zn (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨zu,zy⟩⟩)
    have c := least W sdiff_subset
    have a := card_le_card avoided
    have b := card_sdiff_add_card_eq_card bsub
    have e := card_sdiff_add_card_eq_card nsub
    have f : B.card = A.card := card_image_of_injective _ Subtype.val_injective
    change (T.card : ℤ) - U.card ≤ ((W.biUnion links).card : ℤ) - W.card at c
    change W.card + N.card = U.card at e
    change A.card ≤ N.card
    omega
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  exact ⟨U,uv,une,f,hf,fun y => mem_filter.mp (ok y)⟩

#print axioms orient
end E1189.Expanded
