import SharpGate

/-! # Conservation of the total extra-trigger charge under arbitrary reassignments -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {G H L : Type} [Fintype G] [Fintype H] [Fintype L] [DecidableEq G]

/-- The charged mass exactly exhausts the available labels. -/
theorem every {p : L → ℚ} (hp : ∀ l, 0 < p l) {s : Finset L}
    (hs : (∑ l, p l) ≤ ∑ l ∈ s, p l) : ∀ l, l ∈ s := by
  intro l
  by_contra no
  have bound : (∑ l ∈ insert l s, p l) ≤ ∑ l, p l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hp i).le)
  rw [sum_insert no] at bound
  exact (not_lt_of_ge (bound.trans hs)) (lt_add_of_pos_left _ (hp l))

theorem exhaust {p : L → ℚ} (hp : ∀ l, 0 < p l) (target : H → ℚ)
    (e : G ≃ H) (s : Finset L) (dest : L → G)
    (stock : ∑ l, p l = ∑ v, target v)
    (need : ∀ v, target (e v) ≤ ∑ l ∈ s with dest l = v, p l) :
    (∀ l, l ∈ s) ∧ (∀ v, (∑ l ∈ s with dest l = v, p l) = target (e v)) := by
  have c := sum_le_sum (s:=univ) (fun v _ => need v)
  rw [sum_fiberwise,e.sum_comp,← stock] at c
  have full := every hp c
  have eq : s = univ := eq_univ_of_forall full
  refine ⟨full,fun v => ?_⟩
  have all : (∑ v, target (e v)) = ∑ v, ∑ l ∈ s with dest l = v, p l := by
    rw [sum_fiberwise,e.sum_comp,eq,stock]
  exact ((sum_eq_sum_iff_of_le (s:=univ) (fun t _ => need t)).mp all v (mem_univ _)).symm

/-- A version allowing a label to be sent to an inactive vector. Each
charged label belongs to at most one actual destination. -/
theorem inject_charge (p : L → ℚ) (send : L → Option G) (s : Finset L)
    (v : G → Finset L)
    (to_gate : ∀ g, ∀ l ∈ v g, send l = some g)
    (sub : ∀ g, v g ⊆ s) :
    ∑ g, ∑ l ∈ v g, p l = ∑ l ∈ s with (∃ g, l ∈ v g), p l := by
  have dis : (↑(univ : Finset G) : Set G).PairwiseDisjoint v := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun l hi hj => ne
      (Option.some.inj ((to_gate _ l hi).symm.trans (to_gate _ l hj)))
  have eq : (s.filter (fun l => ∃ g, l ∈ v g)) = univ.biUnion v := by
    ext l
    simp only [mem_filter,mem_biUnion,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨by obtain ⟨g,m⟩ := h; exact sub g m,h⟩⟩
  rw [eq,sum_biUnion dis]

#print axioms exhaust
#print axioms inject_charge
end E1189.Joint.Extra
