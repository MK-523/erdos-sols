import SeparateSum

/-!
# Split a sparse family by its intersection with a fixed part

Every set is recovered from its intersection with X and its complement
inside the set. The total number of tails across all cores equals the
original family size. For a statistic supported on this family, each
tail sum can also be evaluated on the full residual space.
-/
namespace E1189.Grouped
open Finset
open private split_left from SeparateSum

def cores (F : Finset (Finset ℕ)) (X : Finset ℕ) :=
  F.image (fun U => U ∩ X)

def tails (F : Finset (Finset ℕ)) (X L : Finset ℕ) :=
  (F.filter (fun U => U ∩ X = L)).image (fun U => U \ X)

variable {X Y V L S : Finset ℕ} {F : Finset (Finset ℕ)} {n : ℕ}

theorem core_mem (hF : F ⊆ V.powersetCard n) (hl : L ∈ cores F X) :
    L ⊆ X ∧ L.card ≤ n := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hl
  exact ⟨inter_subset_right,(card_le_card inter_subset_left).trans_eq
    (mem_powersetCard.mp (hF hu)).2⟩

theorem tails_sub (eq : X ∪ Y = V) (hF : F ⊆ V.powersetCard n) :
    tails F X L ⊆ Y.powersetCard (n - L.card) := by
  subst V
  intro S hs
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
  obtain ⟨hm,he⟩ := mem_filter.mp hu
  subst L
  obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp (hF hm)
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro d hd
    obtain ⟨hd,hx⟩ := mem_sdiff.mp hd
    exact (mem_union.mp (hsub hd)).resolve_left hx
  have h := card_sdiff_add_card_inter U X
  omega

theorem tails_mem (dis : Disjoint X Y) (hl : L ⊆ X) (hs : S ⊆ Y)
    (h : L ∪ S ∈ F) : S ∈ tails F X L := by
  refine mem_image.mpr ⟨L ∪ S,mem_filter.mpr ⟨h,split_left dis hl hs⟩,?_⟩
  rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hl,empty_union,
    sdiff_eq_self_of_disjoint (Disjoint.mono hs le_rfl dis.symm)]

private theorem reconstruct {U : Finset ℕ} (h : U ∩ X = L) :
    L ∪ (U \ X) = U := by
  subst L
  rw [union_comm,sdiff_union_inter]

theorem split_tails (F : Finset (Finset ℕ)) (X : Finset ℕ) (w : Finset ℕ → ℕ) :
    (∑ L ∈ cores F X, ∑ S ∈ tails F X L, w (L ∪ S)) = ∑ U ∈ F, w U := by
  have maps (U) (hu : U ∈ F) : U ∩ X ∈ cores F X :=
    mem_image_of_mem (fun S => S ∩ X) hu
  rw [← sum_fiberwise_of_maps_to (g := fun U => U ∩ X) maps w]
  apply sum_congr rfl
  intro L _
  rw [tails,sum_image]
  · refine sum_congr rfl fun U hu => congrArg w (reconstruct (mem_filter.mp hu).2)
  intro U hu W hw e
  exact (reconstruct (mem_filter.mp hu).2).symm.trans
    ((congrArg (L ∪ ·) e).trans (reconstruct (mem_filter.mp hw).2))

theorem tails_card (F : Finset (Finset ℕ)) (X : Finset ℕ) :
    (∑ L ∈ cores F X, (tails F X L).card) = F.card := by
  simpa using split_tails F X (fun _ => 1)

theorem tails_bound (F : Finset (Finset ℕ)) (X : Finset ℕ) :
    (∑ L ∈ cores F X, (tails F X L).card) ≤ F.card :=
  (tails_card F X).le

theorem split_sparse (dis : Disjoint X Y) (eq : X ∪ Y = V)
    (hF : F ⊆ V.powersetCard n) (w : Finset ℕ → ℕ)
    (hs : ∀ S ∈ V.powersetCard n, w S ≠ 0 → S ∈ F) :
    (∑ L ∈ cores F X, ∑ S ∈ Y.powersetCard (n-L.card), w (L ∪ S)) =
      ∑ S ∈ V.powersetCard n, w S := by
  have same : ∑ U ∈ F, w U = ∑ U ∈ V.powersetCard n, w U :=
    sum_subset hF fun U hu h => Classical.byContradiction fun he => h (hs U hu he)
  rw [← same,← split_tails F X]
  refine sum_congr rfl fun L hl => Eq.symm ?_
  apply sum_subset (tails_sub eq hF)
  intro S hS hex
  obtain ⟨hL,lc⟩ := core_mem hF hl
  obtain ⟨sub,sc⟩ := mem_powersetCard.mp hS
  by_contra hne
  apply hex
  apply tails_mem dis hL sub
  apply hs _ _ hne
  rw [← eq]
  refine mem_powersetCard.mpr ⟨union_subset (hL.trans subset_union_left)
    (sub.trans subset_union_right),?_⟩
  rw [card_union_of_disjoint (Disjoint.mono hL sub dis),sc,Nat.add_sub_of_le lc]

#print axioms tails_card
#print axioms split_sparse
end E1189.Grouped
