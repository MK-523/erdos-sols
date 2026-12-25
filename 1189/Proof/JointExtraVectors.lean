import JointExtraGate
import SharpSelectors

/-! # Reindexing all nonempty gate vectors by their activating residues -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {m : ℕ} {P : Fin m → Type} [∀ i, Fintype (P i)]

abbrev Point (P : Fin m → Type) := ∀ i, P i

variable (a : Point P)
def active (v : Point P) := ((univ : Finset (Fin m)).filter fun i => v i = a i).image Fin.val

abbrev Vectors := {v : Point P // (active a v).Nonempty}

def pivot (v : Vectors a) : ℕ := (active a v.val).max' v.property

def colors (F : Finset (Finset ℕ)) (v : Vectors a) :=
  C (F.filter (· ⊆ active a v.val)) (pivot a v)

theorem mem_active (v : Point P) (j : Fin m) :
    j.val ∈ active a v ↔ v j = a j := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    obtain rfl := Fin.ext e
    exact (mem_filter.mp hi).2
  exact fun h => mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem sub_active (v : Point P) : active a v ⊆ range m := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr i.isLt

theorem empty_iff (v : Point P) : ¬ (active a v).Nonempty ↔ ∀ j, v j ≠ a j := by
  refine ⟨fun h j eq => h ⟨j.val,(mem_active a v j).mpr eq⟩,?_⟩
  rintro h ⟨_,hi⟩
  obtain ⟨j,mj,_⟩ := mem_image.mp hi
  exact h j (mem_filter.mp mj).2

theorem realize (many : ∀ i, 2 ≤ Fintype.card (P i)) {T : Finset ℕ}
    (sub : T ⊆ range m) (ne : T.Nonempty) : ∃ v : Vectors a, active a v.val = T := by
  choose f hf using fun i => Fintype.exists_ne_of_one_lt_card (many i) (a i)
  let v : Point P := fun i => if i.val ∈ T then a i else f i
  have eq : active a v = T := by
    ext j
    by_cases h : j < m
    · let i : Fin m := ⟨j,h⟩
      change i.val ∈ active a v ↔ i.val ∈ T
      rw [mem_active]
      by_cases b : i.val ∈ T
      · simp [v,b]
      simp [v,b,hf i]
    exact iff_of_false (fun t => h (mem_range.mp (sub_active a v t))) (fun t => h (mem_range.mp (sub t)))
  exact ⟨⟨v,eq.symm ▸ ne⟩,eq⟩

def shift (a₀ : Point P) : Point P ≃ Point P :=
  Equiv.piCongrRight (fun i => Equiv.swap (a i) (a₀ i))

theorem shift_active (a₀ v : Point P) : active a₀ (shift a a₀ v) = active a v := by
  unfold active
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  change Equiv.swap (a i) (a₀ i) (v i) = a₀ i ↔ v i = a i
  exact ⟨fun h => (Equiv.swap (a i) (a₀ i)).injective
    (h.trans (Equiv.swap_apply_left _ _).symm),
    fun h => by rw [h,Equiv.swap_apply_left]⟩

def relabel (a₀ : Point P) : Vectors a ≃ Vectors a₀ :=
  Equiv.subtypeEquiv (shift a a₀) (fun v => by rw [shift_active])

theorem relabel_active (a₀ : Point P) (v : Vectors a) :
    active a₀ (relabel a a₀ v).val = active a v.val := shift_active a a₀ v.val

theorem relabel_pivot (a₀ : Point P) (v : Vectors a) :
    pivot a₀ (relabel a a₀ v) = pivot a v := by
  unfold pivot
  have aux {T U : Finset ℕ} (e : T = U) (h : T.Nonempty) (h' : U.Nonempty) :
      T.max' h = U.max' h' := by subst U; rfl
  exact aux (relabel_active a a₀ v) _ _

theorem relabel_colors (a₀ : Point P) (F : Finset (Finset ℕ)) (v : Vectors a) :
    colors a₀ F (relabel a a₀ v) = colors a F v := by
  unfold colors
  rw [relabel_active,relabel_pivot]

def destination (v : Point P) : Option (Vectors a) :=
  if h : (active a v).Nonempty then some ⟨v,h⟩ else none

theorem assigned (v : Point P) (u : Vectors a) :
    destination a v = some u ↔ v = u.val := by
  unfold destination
  split
  · simp [←Subtype.val_inj]
  · next h => exact iff_of_false (by simp) (fun eq => h (eq ▸ u.property))

#print axioms realize
#print axioms relabel_colors
#print axioms assigned
end E1189.Joint.Extra
