import AnchorInteger
import ArithmeticGap

/-! A grouping rule on a fixed finite pool of moduli. Rows fixing at
most one selected digit are read first. They suffice to determine all
free lower digits, before any of the other rows have been chosen. -/

noncomputable section
namespace E1189.Grouped
open Finset Expanded Barrier
open scoped Classical
set_option maxHeartbeats 1000000

variable {A B : Finset Digit} {L S T V : Finset ℕ} {b : ℕ}

def fixed (A : Finset Digit) (V : Finset ℕ) :=
  V.filter fun d => (support A d).card ≤ 1

def moving (A : Finset Digit) (V : Finset ℕ) :=
  V.filter fun d => 1 < (support A d).card

def heavy (A : Finset Digit) (b : ℕ) (L : Finset ℕ) :=
  univ.filter fun i => alphabet A i - b < (group (support A) L i).card

def free (A B : Finset Digit) (b : ℕ) (L : Finset ℕ) : Finset ↥B :=
  if (heavy A b L).card = 1 then
    univ.filter fun v => ∀ i ∈ heavy A b L,
      2 * ((group (support A) L i).card - (alphabet A i - b)) <
        (Marks L (support A) (support B) i v).card
  else ∅

def key (A B : Finset Digit) (b : ℕ) (L : Finset ℕ) (d : ℕ) :
    ℕ ⊕ (Finset ↥A × Finset ↥B) :=
  if (free A B b L).Nonempty then
    Sum.inr (support A d,support B d \ free A B b L)
  else Sum.inl d

structure Data (A B : Finset Digit) (b : ℕ) (V : Finset ℕ) : Prop where
  split : Split A B
  valid : Valid V
  listed : ∀ d ∈ V, Listed A B d
  hb : 0 < b
  rad : ∀ i, b ≤ alphabet A i

lemma separate (hL : L ⊆ fixed A V) (hS : S ⊆ moving A V) :
    Disjoint L S := by
  refine disjoint_left.mpr fun d hl hs => ?_
  exact (mem_filter.mp (hS hs)).2.not_ge (mem_filter.mp (hL hl)).2

def joinRows (L S : Finset ℕ) : ↥L ⊕ ↥S → ℕ := Sum.elim Subtype.val Subtype.val

lemma injective_rows (h : Disjoint L S) : Function.Injective (joinRows L S) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · exact False.elim (disjoint_left.mp h x.property (show x.val ∈ S by
      rw [show x.val = y.val from he]; exact y.property))
  · exact False.elim (disjoint_left.mp h y.property (show y.val ∈ S by
      rw [show y.val = x.val from he.symm]; exact x.property))
  · exact congrArg Sum.inr (Subtype.ext he)

lemma image_rows (L S : Finset ℕ) : univ.image (joinRows L S) = L ∪ S := by
  ext d
  simp only [mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨x|x,rfl⟩
    · exact Or.inl x.property
    · exact Or.inr x.property
  rintro (h|h)
  · exact ⟨Sum.inl ⟨d,h⟩,rfl⟩
  · exact ⟨Sum.inr ⟨d,h⟩,rfl⟩

theorem same_group (hS : S ⊆ moving A V) (L : Finset ℕ) (i : ↥A) :
    group (support A) (L ∪ S) i = group (support A) L i := by
  ext d
  simp only [group,mem_filter,mem_union]
  constructor
  · rintro ⟨h|h,he⟩
    · exact ⟨h,he⟩
    have g := (mem_filter.mp (hS h)).2
    simp [he] at g
  exact fun h => ⟨Or.inl h.1,h.2⟩

lemma groups_image (hS : S ⊆ moving A V) (L : Finset ℕ) (i : ↥A) :
    (group (fun x => support A (joinRows L S x)) univ i).image (joinRows L S) =
      group (support A) L i := by
  rw [← same_group hS L i,← image_rows L S]
  ext d
  simp only [group,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨hm,he⟩,rfl⟩
    exact ⟨⟨x,hm,rfl⟩,he⟩
  rintro ⟨⟨x,hm,rfl⟩,he⟩
  exact ⟨x,⟨hm,he⟩,rfl⟩

theorem groups_card (hL : L ⊆ fixed A V) (hS : S ⊆ moving A V) (i : ↥A) :
    (group (fun x => support A (joinRows L S x)) univ i).card =
      (group (support A) L i).card := by
  rw [← groups_image hS L i,card_image_of_injective _ (injective_rows (separate hL hS))]

theorem marks_card (hL : L ⊆ fixed A V) (hS : S ⊆ moving A V) (i : ↥A) (v : ↥B) :
    (Marks univ (fun x => support A (joinRows L S x))
      (fun x => support B (joinRows L S x)) i v).card =
      (Marks L (support A) (support B) i v).card := by
  have eq : (Marks univ (fun x => support A (joinRows L S x))
      (fun x => support B (joinRows L S x)) i v).image (joinRows L S) =
      Marks L (support A) (support B) i v := by
    unfold Marks
    rw [← groups_image hS L i]
    ext d
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨x,⟨hm,he⟩,rfl⟩
      exact ⟨⟨x,hm,rfl⟩,he⟩
    rintro ⟨⟨x,hm,rfl⟩,he⟩
    exact ⟨x,⟨hm,he⟩,rfl⟩
  rw [← eq,card_image_of_injective _ (injective_rows (separate hL hS))]

theorem obtain_certificate (h : Data A B b V) (hL : L ⊆ fixed A V)
    (hS : S ⊆ moving A V) (hs : L.card + S.card < b*b)
    (non : (free A B b L).Nonempty) :
    ∃ i, Certificate (alphabet A) b univ (fun x => support A (joinRows L S x))
      (fun x => support B (joinRows L S x)) i (free A B b L) := by
  have uniq : (heavy A b L).card = 1 := by
    by_contra hn
    simp [free,hn] at non
  obtain ⟨i,hi⟩ := card_eq_one.mp uniq
  refine ⟨i,h.hb,h.rad,?_,?_,?_⟩
  · simpa using hs
  · intro j hn
    rw [groups_card hL hS]
    by_contra! gt
    have mem : j ∈ heavy A b L := mem_filter.mpr ⟨mem_univ _,gt⟩
    rw [hi] at mem
    exact hn (mem_singleton.mp mem)
  · intro v hv
    rw [groups_card hL hS,marks_card hL hS]
    rw [free,if_pos uniq] at hv
    exact (mem_filter.mp hv).2 i (by rw [hi]; exact mem_singleton_self i)

lemma sub_rows (hL : L ⊆ fixed A V) (hS : S ⊆ moving A V) : L ∪ S ⊆ V :=
  union_subset (hL.trans (filter_subset _ _)) (hS.trans (filter_subset _ _))

lemma row_mem (hL : L ⊆ fixed A V) (hS : S ⊆ moving A V) (x : ↥L ⊕ ↥S) :
    joinRows L S x ∈ V := by
  apply sub_rows hL hS
  rw [← image_rows]
  exact mem_image_of_mem _ (mem_univ x)

/-- A single class of occupancy vectors has constant irreducibility. -/
theorem invariant (h : Data A B b V) (hL : L ⊆ fixed A V)
    (hS : S ⊆ moving A V) (hT : T ⊆ moving A V) (hs : L.card + S.card < b*b)
    (f : ↥S ≃ ↥T) (hf : ∀ x : ↥S, key A B b L x.val = key A B b L (f x).val) :
    Irred (L ∪ S) ↔ Irred (L ∪ T) := by
  by_cases non : (free A B b L).Nonempty
  · obtain ⟨i,cert⟩ := obtain_certificate h hL hS hs non
    let e : ↥L ⊕ ↥S ≃ ↥L ⊕ ↥T := Equiv.sumCongr (Equiv.refl _) f
    let m := joinRows L S
    let n := joinRows L T ∘ e
    have hn : univ.image n = L ∪ T := by
      rw [← image_rows L T]
      ext d
      simp only [n,Function.comp_apply,mem_image,mem_univ,true_and]
      exact (e.surjective.exists (p := fun a => joinRows L T a = d)).symm
    have agree (x : ↥L ⊕ ↥S) :
        support A (m x) = support A (n x) ∧
        support B (m x) \ free A B b L = support B (n x) \ free A B b L := by
      cases x with
      | inl x => exact ⟨rfl,rfl⟩
      | inr x =>
        have hh := hf x
        simp only [key,if_pos non,Sum.inr.injEq,Prod.mk.injEq] at hh
        exact hh
    have ch : Change A B univ m n (free A B b L) := by
      refine ⟨h.split,fun x => h.listed _ (row_mem hL hS x),
        fun x => h.listed _ (row_mem hL hT (e x)),
        injective_rows (separate hL hS),(injective_rows (separate hL hT)).comp e.injective,
        fun x _ => h.valid _ (row_mem hL hS x),fun x _ => h.valid _ (row_mem hL hT (e x)),
        fun x => (agree x).1.symm,?_,?_,?_⟩
      · rintro (x|x) _ hc
        · rfl
        exact False.elim ((mem_filter.mp (hS x.property)).2.not_ge hc)
      · intro x _ v hv
        by_cases hu : v ∈ free A B b L
        · exact mem_union_right _ hu
        have hv' := mem_sdiff.mpr ⟨hv,hu⟩
        rw [← (agree x).2] at hv'
        exact mem_union_left _ (mem_sdiff.mp hv').1
      · intro x _ v hv
        by_cases hu : v ∈ free A B b L
        · exact mem_union_right _ hu
        have hv' := mem_sdiff.mpr ⟨hv,hu⟩
        rw [(agree x).2] at hv'
        exact mem_union_left _ (mem_sdiff.mp hv').1
    rw [← image_rows L S,← hn]
    exact ch.irred cert
  have heq (x : ↥S) : x.val = (f x).val := by simpa only [key,if_neg non,Sum.inl.injEq] using hf x
  have eq : S = T := by
    ext d
    constructor
    · intro h
      have hd : d = (f ⟨d,h⟩).val := heq ⟨d,h⟩
      exact hd.symm ▸ (f ⟨d,h⟩).property
    intro h
    obtain ⟨x,hx⟩ := f.surjective ⟨d,h⟩
    have hd : x.val = d := (heq x).trans (congrArg Subtype.val hx)
    exact hd ▸ x.property
  rw [eq]

#print axioms invariant
end E1189.Grouped

