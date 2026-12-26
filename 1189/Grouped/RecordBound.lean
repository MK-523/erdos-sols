import Histogram

/-!
# Number of representatives needed by the census

Whenever x < y have the same key, no canonical representative contains
y while omitting x. This saves at least (|V|-2 choose n-1) tests. A second
bound uses only the sizes of the blocks.
-/

noncomputable section
namespace E1189.BlockCount
open Finset

variable {K : Type} [DecidableEq K]

/-- The number of terms in the census, counting one test per vector. -/
def records (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :=
  (histograms (classes V key) n).card

theorem records_capacity (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    records V key n ≤ ∏ i, ((classes V key i).card + 1) := by
  unfold records histograms
  apply (card_filter_le _ _).trans
  rw [Fintype.card_piFinset]
  simp

private def reps (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :=
  (histograms (classes V key) n).image (representative (classes V key))

private theorem reps_card (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    (reps V key n).card = records V key n := by
  unfold reps
  apply card_image_of_injOn
  intro r hr s hs he
  have hd := classes_disjoint V key
  have hm := representative_mem (mem_histograms.mp hr).1
  have hm' := representative_mem (mem_histograms.mp hs).1
  rw [he] at hm
  funext i
  exact (((mem hd).mp hm).2 i).symm.trans (((mem hd).mp hm').2 i)

private theorem reps_subset (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    reps V key n ⊆ V.powersetCard n := by
  intro S hs
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
  exact class_size hr (representative_mem (mem_histograms.mp hr).1)

theorem records_le (V : Finset ℕ) (key : ℕ → K) (n : ℕ) :
    records V key n ≤ V.card.choose n := by
  simpa only [reps_card,card_powersetCard] using card_le_card (reps_subset V key n)

private theorem first_closed {B : Finset ℕ} {x y r : ℕ}
    (hx : x ∈ B) (hxy : x < y) (hy : y ∈ firstIn B r) :
    x ∈ firstIn B r := by
  let l := B.sort (· ≤ ·)
  have s : (l.take r ++ l.drop r).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop]
    exact pairwise_sort B _
  have a : x ∈ l.take r ++ l.drop r := by
    rw [List.take_append_drop]
    exact (mem_sort _).mpr hx
  rcases List.mem_append.mp a with h|h
  · exact List.mem_toFinset.mpr h
  exact False.elim (hxy.not_ge ((List.pairwise_append.mp s).2.2 y
    (List.mem_toFinset.mp hy) x h))

private theorem reps_closed {V S : Finset ℕ} {key : ℕ → K} {n x y : ℕ}
    (hs : S ∈ reps V key n) (hx : x ∈ V) (hxy : x < y)
    (he : key x = key y) (hy : y ∈ S) : x ∈ S := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  have hm := (mem_powersetCard.mp (firstIn_mem ((mem_histograms.mp hr).1 i))).1 hy
  have hx' : x ∈ classes V key i := mem_filter.mpr ⟨hx,he.trans (mem_filter.mp hm).2⟩
  exact mem_biUnion.mpr ⟨i,hi,first_closed hx' hxy hy⟩

private theorem saving_ordered {V : Finset ℕ} {key : ℕ → K} {n x y : ℕ}
    (hn : 0 < n) (hx : x ∈ V) (hy : y ∈ V) (hxy : x < y) (he : key x = key y) :
    records V key n + (V.card-2).choose (n-1) ≤ V.card.choose n := by
  let U := ((V.erase x).erase y).powersetCard (n-1)
  let W := U.image (insert y)
  have no_y (S : Finset ℕ) (hs : S ∈ U) : y ∉ S := fun h =>
    (mem_erase.mp ((mem_powersetCard.mp hs).1 h)).1 rfl
  have wc : W.card = (V.card-2).choose (n-1) := by
    unfold W
    rw [card_image_of_injOn]
    · unfold U
      rw [card_powersetCard,card_erase_of_mem (mem_erase.mpr ⟨hxy.ne',hy⟩),
        card_erase_of_mem hx, Nat.sub_sub]
    intro S hs T ht h
    have e := congrArg (fun A : Finset ℕ => A.erase y) h
    simpa only [erase_insert (no_y S hs),erase_insert (no_y T ht)] using e
  have wh : W ⊆ V.powersetCard n := by
    intro S hS
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hS
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp ht
    refine mem_powersetCard.mpr ⟨insert_subset hy
      (sub.trans ((erase_subset _ _).trans (erase_subset _ _))),?_⟩
    rw [card_insert_of_notMem (no_y T ht),hc]
    omega
  have dis : Disjoint (reps V key n) W := by
    apply disjoint_left.mpr
    intro S hs hS
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hS
    have hh := reps_closed hs hx hxy he (mem_insert_self y T)
    have hxT := (mem_insert.mp hh).resolve_left hxy.ne
    exact (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp ht).1 hxT)).2).1 rfl
  have b := card_le_card (union_subset (reps_subset V key n) wh)
  rwa [card_union_of_disjoint dis, reps_card, wc, card_powersetCard] at b

/-- Any merged pair yields a quantitative reduction relative to listing
all n-element subsets. -/
theorem records_saving {V : Finset ℕ} {key : ℕ → K} {n x y : ℕ}
    (hn : 0 < n) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) (he : key x = key y) :
    records V key n + (V.card-2).choose (n-1) ≤ V.card.choose n := by
  rcases lt_or_gt_of_ne ne with l|g
  · exact saving_ordered hn hx hy l he
  exact saving_ordered hn hy hx g he.symm

/-- Strict savings for every nontrivial target size whenever a block
contains two or more distinct moduli. -/
theorem records_lt {V : Finset ℕ} {key : ℕ → K} {n : ℕ}
    (hn : 0 < n) (hv : n < V.card)
    (hb : ∃ i, 1 < (classes V key i).card) :
    records V key n < V.card.choose n := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hi
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have h := records_saving (key := key) hn hx hy ne (ex.trans ey.symm)
  have p := Nat.choose_pos (show n-1 ≤ V.card-2 by omega)
  omega

#print axioms records_capacity
#print axioms records_le
#print axioms records_saving
#print axioms records_lt
end E1189.BlockCount
