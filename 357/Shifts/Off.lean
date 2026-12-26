import Zero

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 1200000
variable {N : ℕ}
local notation "G" => ZMod N

/-- Representations in which the second endpoints have distinct labels. -/
def offHits (C P : Finset G) {ι : Type} [DecidableEq ι] (b : G → ι) (t : G) : ℕ :=
  ∑ x ∈ C ×ˢ P, ∑ y ∈ C ×ˢ P,
    if x.1-x.2-(y.1-y.2)=t ∧ b x.2 ≠ b y.2 then 1 else 0

theorem split_hits (C P : Finset G) {ι : Type} [DecidableEq ι]
    (B : Finset ι) (b : G → ι) (labels : ∀ x ∈ P, b x ∈ B) (t : G) :
    hits C P C P t =
      offHits C P b t + ∑ i ∈ B, hits C (windows P b i) C (windows P b i) t := by
  have inner (i : ι) : hits C (windows P b i) C (windows P b i) t =
      ∑ x ∈ C ×ˢ P, ∑ y ∈ C ×ˢ P,
        if b x.2 = i ∧ b y.2 = i ∧ x.1-x.2-(y.1-y.2)=t then 1 else 0 := by
    have ww : C ×ˢ windows P b i = (C ×ˢ P).filter (fun x => b x.2 = i) := by
      ext p
      simp [windows, and_assoc]
    unfold hits
    rw [ww, sum_filter]
    refine sum_congr rfl ?_
    intro x _
    by_cases hi : b x.2 = i
    · rw [if_pos hi, sum_filter]
      refine sum_congr rfl ?_
      intro y _
      by_cases hj : b y.2 = i <;> simp [hi,hj]
    · simp [hi]
  simp only [inner]
  unfold hits offHits
  rw [sum_comm (s := B), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_comm (s := B), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y _
  rw [sum_eq_single_of_mem (b x.2) (labels _ (mem_product.mp hx).2)]
  · by_cases he : b x.2 = b y.2
    · simp [he]
    · simp [he, Ne.symm he]
  · intro j _ hj
    simp [Ne.symm hj]

theorem off_zero {C P X : Finset G} {ι : Type} [DecidableEq ι] (b : G → ι)
    (h : Thin X) (cx : C ⊆ X) (px : P ⊆ X) (sep : Disjoint C P) :
    offHits C P b 0 = 0 := by
  unfold offHits
  refine sum_eq_zero ?_
  intro x hx
  refine sum_eq_zero ?_
  intro y hy
  refine if_neg ?_
  rintro ⟨he, hne⟩
  obtain ⟨x₁,x₂⟩ := mem_product.mp hx
  obtain ⟨y₁,y₂⟩ := mem_product.mp hy
  have neq : x.1 ≠ x.2 := fun z => disjoint_left.mp sep x₁ (z.symm ▸ x₂)
  have eq := h _ (cx x₁) _ (px x₂) _ (cx y₁) _ (px y₂) (sub_eq_zero.mp he) neq
  exact hne (congrArg b eq.2)

#print axioms Echo357.split_hits
#print axioms Echo357.off_zero
end Echo357
