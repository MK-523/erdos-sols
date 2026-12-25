import SharpLowerDensity

/-! # Complete ranges of subset sums from reserved units

An increment equal to the number of units plus one is also allowed.
This includes the useful case of purely binary unit increments.
-/
namespace E1189.SharpFill
open Finset
open scoped Classical
variable {ι : Type*} {A R : Finset ι} {w : ι → ℕ} {k n : ℕ}

theorem greedy (cap : ∀ a ∈ A, w a ≤ n+1) (hi : k ≤ (∑ t ∈ A, w t) + n) :
    ∃ F ⊆ A, (∑ t ∈ F, w t) ≤ k ∧ k ≤ (∑ t ∈ F, w t) + n := by
  induction A using Finset.induction_on generalizing k with
  | empty => exact ⟨∅,Subset.rfl,by simp,hi⟩
  | @insert a A ha ih =>
    have cap' : ∀ b ∈ A, w b ≤ n+1 := fun _ hb => cap _ (mem_insert_of_mem hb)
    have hwa := cap a (mem_insert_self _ _)
    by_cases h : w a ≤ k
    · rw [sum_insert ha] at hi
      obtain ⟨F,hF,lo,up⟩ := ih (k:=k-w a) cap' (by omega)
      have ne : a ∉ F := fun b => ha (hF b)
      refine ⟨insert a F,insert_subset_insert a hF,?_⟩
      rw [sum_insert ne]
      omega
    · exact ⟨∅,empty_subset _,by simp,by rw [sum_empty];omega⟩

theorem select (sub : R ⊆ A) (units : ∀ i ∈ R, w i = 1)
    (cap : ∀ i ∈ A, w i ≤ R.card+1) (hi : k ≤ (∑ t ∈ A, w t)) :
    ∃ F ⊆ A, (∑ t ∈ F, w t) = k := by
  have sumR : (∑ t ∈ R, w t) = R.card := by
    rw [sum_congr rfl units, sum_const, smul_eq_mul, mul_one]
  rw [←sum_sdiff sub,sumR] at hi
  obtain ⟨F,subF,lo,up⟩ := greedy (A:=A \ R) (n:=R.card)
    (fun _ hb => cap _ (mem_sdiff.mp hb).1) hi
  obtain ⟨U,subU,card⟩ := exists_subset_card_eq (show k - (∑ t ∈ F, w t) ≤ R.card by omega)
  have sumU : (∑ t ∈ U, w t) = U.card := by
    rw [sum_congr rfl (show ∀ i ∈ U, w i = 1 from fun _ hu => units _ (subU hu)),
      sum_const,smul_eq_mul,mul_one]
  have dis : Disjoint F U := disjoint_left.mpr fun _ hf hu =>
    (mem_sdiff.mp (subF hf)).2 (subU hu)
  refine ⟨F ∪ U,union_subset (subF.trans sdiff_subset) (subU.trans sub),?_⟩
  rw [sum_union dis,sumU,card]
  omega

/-- A position is labelled by a row and a position within that row. -/
abbrev Position (ι : Type*) := Σ _ : ι, ℕ

def positions (A : Finset ι) (lo hi : ι → ℕ) : Finset (Position ι) :=
  A.sigma fun t => Ico (lo t) (hi t)

theorem positions_sum (A : Finset ι) (lo hi w : ι → ℕ) :
    (∑ p ∈ positions A lo hi, w p.1) = ∑ t ∈ A,(hi t-lo t)*w t := by
  simp [positions,sum_sigma,smul_eq_mul]

theorem positions_card (A : Finset ι) (lo hi : ι → ℕ) :
    (positions A lo hi).card = ∑ t ∈ A, (hi t-lo t) := by
  simp [positions,card_sigma]

theorem position_counts {lo hi : ι → ℕ} {F : Finset (Position ι)}
    (hs : F ⊆ positions A lo hi) (w : ι → ℕ) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ hi i - lo i) ∧
      (∑ i ∈ A,c i*w i) = ∑ p ∈ F,w p.1 := by
  let U := fun i => F.filter (fun p => p.1 = i)
  refine ⟨fun i => (U i).card,?_,?_⟩
  · intro i
    have sub : U i ⊆ positions {i} lo hi := by
      intro p hp
      obtain ⟨m,e⟩ := mem_filter.mp hp
      exact mem_sigma.mpr ⟨mem_singleton.mpr e,(mem_sigma.mp (hs m)).2⟩
    simpa [positions_card] using card_le_card sub
  · have map : ∀ p ∈ F,p.fst ∈ A := fun _ hp => (mem_sigma.mp (hs hp)).1
    rw [←sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro i _
    change (U i).card * w i = ∑ p ∈ U i,w p.1
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun p hp => congrArg w (mem_filter.mp hp).2.symm)

#print axioms select
#print axioms position_counts
end E1189.SharpFill
