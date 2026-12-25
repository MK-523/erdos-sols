import DenseConcreteLift
noncomputable section
namespace E1189.Dense.Concrete.Data
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ P T : Finset ℕ} {n : Row m → ℕ}
variable (a : Data m E P₀ n)

theorem all_sections (ht : T ∈ family s) (v : Book.Choices (N s b)) :
    ∃ P ∈ tuples s b, lift s b P = T.image (a.select v) ∧ P.card = T.card := by
  let L := T.image (a.select v)
  let P := L.image (p s b)
  have h := a.base.base
  have inj : Set.InjOn (a.select v) ↑T := by
    intro i hi j hj e
    rw [←a.sectionAt v i ((shape ht).2.2 hi),e,a.sectionAt v j ((shape ht).2.2 hj)]
  have key (j : ℕ) (hj : j ∈ T) :
      group b (p s b (a.select v j)) = s.c+j := by
    rw [p_label h,a.sectionAt v j ((shape ht).2.2 hj)]
  have supp : support b P = T.image (s.c+·) := by
    unfold support P L
    rw [image_image,image_image]
    exact image_congr fun j hj => key j hj
  refine ⟨P,mem_tuples a.base ⟨supp.symm ▸ (mem_filter.mp ht).2,?_,?_⟩,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    obtain ⟨j,hk,rfl⟩ := mem_image.mp hw
    rw [key i hm,key j hk] at e
    rw [Nat.add_left_cancel e]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [p_label h]
    exact p_mem i
  · ext i
    simp only [lift,P,mem_filter,mem_univ,true_and]
    exact ⟨fun e => by
      obtain ⟨j,hj,eq⟩ := mem_image.mp e
      exact p_inj s h eq ▸ hj, mem_image_of_mem _⟩
  · unfold P L
    rw [card_image_of_injective _ (p_inj s h),card_image_of_injOn inj]
#print axioms all_sections
end E1189.Dense.Concrete.Data
