import Structure1189

/-!
# Counting independent choices in disjoint blocks of moduli

A set with prescribed occupancy numbers in disjoint blocks corresponds
bijectively to one subset of the required size in each block. This also
matches the labels of any two such sets while preserving the blocks.
-/

noncomputable section
namespace E1189.BlockCount
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- Produce an unordered set by choosing a subset independently in each block. -/
def family (D : ι → Finset ℕ) (r : ι → ℕ) : Finset (Finset ℕ) :=
  (Fintype.piFinset (fun i => (D i).powersetCard (r i))).image fun f => univ.biUnion f

variable {D : ι → Finset ℕ} {r : ι → ℕ} {S T : Finset ℕ}

omit [Fintype ι] in
private theorem unique_block (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    {x : ℕ} {i j : ι} (hi : x ∈ D i) (hj : x ∈ D j) : i = j :=
  Classical.byContradiction fun ne => disjoint_left.mp (hd i j ne) hi hj

private theorem recover (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    {f : ι → Finset ℕ} (hf : ∀ i, f i ⊆ D i) (i : ι) :
    (univ.biUnion f) ∩ D i = f i := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,hi⟩ := mem_inter.mp h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    rw [unique_block hd hi (hf j hj)]
    exact hj
  exact fun h => mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,hf i h⟩

theorem mem (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    S ∈ family D r ↔ S ⊆ univ.biUnion D ∧ ∀ i, (S ∩ D i).card = r i := by
  rw [family,mem_image]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have h i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)
    constructor
    · intro x hx
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,(h i).1 he⟩
    intro i
    rw [recover hd (fun j => (h j).1)]
    exact (h i).2
  rintro ⟨hs,hc⟩
  refine ⟨fun i => S ∩ D i, Fintype.mem_piFinset.mpr (fun i =>
    mem_powersetCard.mpr ⟨inter_subset_right,hc i⟩),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨_,_,he⟩ := mem_biUnion.mp h
    exact (mem_inter.mp he).1
  intro h
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hs h)
  exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨h,hx⟩⟩

theorem card (D : ι → Finset ℕ) (r : ι → ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    (family D r).card = ∏ i, (D i).card.choose (r i) := by
  rw [family,card_image_of_injOn,Fintype.card_piFinset]
  · simp only [card_powersetCard]
  intro f hf g hg he
  have sf i := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)).1
  have sg i := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hg i)).1
  change univ.biUnion f = univ.biUnion g at he
  funext i
  rw [← recover hd sf i,← recover hd sg i,he]

theorem size (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hs : S ∈ family D r) :
    S.card = ∑ i, r i := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
  have h i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => (h i).2
  exact fun i _ j _ ne => Disjoint.mono (h i).1 (h j).1 (hd i j ne)

private def parts (D : ι → Finset ℕ) (S : Finset ℕ) :=
  (i : ι) × ↥(S ∩ D i : Finset ℕ)

private def forgetBlock (D : ι → Finset ℕ) (S : Finset ℕ) :
    parts D S → ↥S :=
  fun a => ⟨a.2.val,(mem_inter.mp a.2.property).1⟩

private def combine (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hs : S ⊆ univ.biUnion D) : parts D S ≃ ↥S :=
  Equiv.ofBijective (forgetBlock D S) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ he
      have h : a.val = b.val := congrArg Subtype.val he
      have h' := (mem_inter.mp a.property).2
      rw [h] at h'
      have ij := unique_block hd h' (mem_inter.mp b.property).2
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · intro x
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp (hs x.property)
      exact ⟨⟨i,⟨x.val,mem_inter.mpr ⟨x.property,hx⟩⟩⟩,rfl⟩)

/-- Bijection of labels preserving the block of each modulus. -/
theorem match_sets (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hs : S ∈ family D r) (ht : T ∈ family D r) :
    ∃ f : ↥S ≃ ↥T, ∀ x : ↥S, ∀ i, x.val ∈ D i → (f x).val ∈ D i := by
  obtain ⟨hs,hcs⟩ := (mem hd).mp hs
  obtain ⟨ht,hct⟩ := (mem hd).mp ht
  let e (i : ι) : ↥(S ∩ D i : Finset ℕ) ≃ ↥(T ∩ D i : Finset ℕ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hcs,hct])
  let mid : parts D S ≃ parts D T := Equiv.sigmaCongrRight e
  refine ⟨(combine hd hs).symm.trans (mid.trans (combine hd ht)),?_⟩
  intro x i hx
  let a : parts D S := ⟨i,⟨x.val,mem_inter.mpr ⟨x.property,hx⟩⟩⟩
  have h : (combine hd hs).symm x = a := (Equiv.symm_apply_eq _).mpr rfl
  rw [Equiv.trans_apply,h]
  exact (mem_inter.mp (e i a.2).property).2

#print axioms mem
#print axioms card
#print axioms size
#print axioms match_sets
end E1189.BlockCount
