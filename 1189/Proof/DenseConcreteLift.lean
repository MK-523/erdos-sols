import DenseConcrete
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ P T : Finset ℕ} {n : Row m → ℕ}

def lift (s : Scale t) (b : ℕ) (P : Finset ℕ) := univ.filter fun i : I s b => p s b i ∈ P
def family (s : Scale t) :=
  (range (count s)).powerset.filter fun T => Allowed s (T.image (s.c+·))

theorem lift_image (hp : P ∈ tuples s b) : (lift s b P).image (p s b) = P := by
  have bp := (mem_filter.mp hp).2
  ext r
  constructor
  · intro hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp hi).2
  · intro hr
    obtain ⟨i,rfl⟩ := p_surj (bp.primes r hr) (bp.allowed.sub (mem_image_of_mem _ hr))
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩

theorem lift_card (hb : 2 ≤ b) (hp : P ∈ tuples s b) : (lift s b P).card = P.card := by
  have e := congrArg Finset.card (lift_image hp)
  rwa [card_image_of_injective _ (p_inj s hb)] at e

theorem lift_inj (hb : 2 ≤ b) (hp : P ∈ tuples s b) : Set.InjOn (g (s:=s) (b:=b)) (↑(lift s b P) : Set (I s b)) := by
  intro i hi j hj e
  apply p_inj s hb
  apply (mem_filter.mp hp).2.separate (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [p_label hb,p_label hb,e]

theorem lift_family (hb : 2 ≤ b) (hp : P ∈ tuples s b) : (lift s b P).image g ∈ family s := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr i.1.isLt
  · have eq : ((lift s b P).image g).image (s.c+·) = support b P := by
      conv_rhs => rw [support,←lift_image hp,image_image]
      rw [image_image]
      exact image_congr fun i _ => (p_label hb i).symm
    rw [eq]
    exact (mem_filter.mp hp).2.allowed

theorem shape (h : T ∈ family s) :
    2 ≤ T.card ∧ T.card ≤ s.D ∧ T ⊆ range (count s) := by
  obtain ⟨mem,v⟩ := mem_filter.mp h
  have eq : (T.image (s.c+·)).card = T.card :=
    card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)
  exact ⟨eq ▸ v.many,eq ▸ v.size,mem_powerset.mp mem⟩

theorem family_top {U : Finset ℕ} (h : T ∈ family s) (u : U ∈ family s)
    (sub : U ⊆ T) {j : ℕ} (hj : j ∈ T) (top : ∀ i ∈ T, i ≤ j) : j ∈ U := by
  have v : s.c+j ∈ U.image (s.c+·) := by
    apply (mem_filter.mp u).2.common (mem_filter.mp h).2 (image_subset_image sub)
      (mem_image_of_mem _ hj)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact Nat.add_le_add_left (top i hi) _
  obtain ⟨i,hi,e⟩ := mem_image.mp v
  exact Nat.add_left_cancel e ▸ hi

namespace Data
variable (a : Data m E P₀ n)

theorem sectionAt (v : Book.Choices (N s b)) (j : ℕ) (hj : j ∈ range (count s)) :
    g (a.select v j) = j := by
  rw [a.select_eq v j (mem_range.mp hj)]

theorem realize (hp : P ∈ tuples s b) :
    ∃ v : Book.Choices (N s b), ((lift s b P).image g).image (a.select v) = lift s b P := by
  let L := lift s b P
  have pick (j : ℕ) : ∃ w : Fin (N s b j), ∀ i ∈ L, g i = j →
      (if h : j < count s then (⟨⟨j,h⟩,w⟩ : I s b) else i) = i := by
    by_cases m : ∃ i ∈ L, g i = j
    · obtain ⟨i,hi,rfl⟩ := m
      refine ⟨i.2,fun y hy e => ?_⟩
      rw [dif_pos i.1.isLt]
      exact (lift_inj a.base.base hp hy hi e).symm
    · exact ⟨⟨0,a.positive _⟩,fun i hi e => (m ⟨i,hi,e⟩).elim⟩
  choose v hv using pick
  refine ⟨v,?_⟩
  rw [image_image]
  apply Eq.trans _ image_id
  apply image_congr
  intro i hi
  have e := hv (g i) i hi rfl
  rw [dif_pos i.1.isLt] at e
  rw [Function.comp_apply,a.select_eq v _ i.1.isLt]
  exact e

#print axioms realize
end Data
end E1189.Dense.Concrete
