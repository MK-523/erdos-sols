import Against

/-! # Counting the gates and selectors under arbitrary reassignment -/
noncomputable section
namespace E1189.Construct.Data.Against
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P]
  {d : Data I P Q} (a : d.Against)

private theorem remaining {L V : Type} [Fintype L] [Fintype V] [DecidableEq V]
    (on : L → Prop) (f : L → V) {n : ℕ} (eq : n + Fintype.card L = Fintype.card V) :
    n ≤ (univ \ (univ.filter on).image f).card ∧
    ((univ \ (univ.filter on).image f).card = n → ∀ l, on l) := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have le : ((univ.filter on).image f).card ≤ (univ.filter on).card := card_image_le
  have ub : (univ.filter on).card ≤ Fintype.card L := card_le_univ _
  refine ⟨by omega,fun h l => ?_⟩
  have full : univ.filter on = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  exact (mem_filter.mp (show l ∈ univ.filter on by rw [full]; exact mem_univ _)).2

private theorem gates_eq :
    (Gates.designated d.zero).card + Fintype.card d.GRow = Fintype.card d.Gate := by
  have gg : Gates.designated d.zero =
      univ.filter (fun w : d.Gate => Gates.two (fun i y => y = d.zero i) w) := by
    ext w
    simp only [Gates.mem_designated,mem_filter,mem_univ,true_and]
  unfold GRow
  rw [Fintype.card_subtype,gg]
  exact (card_filter_add_card_filter_not (s:=univ)
    (fun w : d.Gate => Gates.two (fun i y => y = d.zero i) w)).trans (card_univ)

theorem gate_lower : (Gates.designated d.zero).card ≤ a.missed.card := by
  exact (remaining (fun u => a.on (d.gates u))
    (fun u => (d.point (a.target (d.gates u))).gate) gates_eq).1

theorem gate_full (eq : a.missed.card = (Gates.designated d.zero).card) :
    ∀ u, a.on (d.gates u) := by
  exact (remaining (fun u => a.on (d.gates u))
    (fun u => (d.point (a.target (d.gates u))).gate) gates_eq).2 eq

private theorem selector_eq (ok : d.Fits) (i : I) :
    d.J i + Fintype.card (Fin (d.H i - d.J i)) = Fintype.card (d.Sel i) := by
  rw [Fintype.card_fin,Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Nat.add_sub_of_le (ok.selector i)

private theorem unpack_card (i : I) :
    (a.sel i).card = (a.selFree i).card := by
  refine card_image_of_injective _ ?_
  intro u v h
  funext j
  exact Fin.ext (congrFun h j)

theorem sel_lower (ok : d.Fits) (i : I) : d.J i ≤ (a.sel i).card := by
  rw [a.unpack_card]
  exact (remaining (fun u => a.on (d.selectors ⟨i,u⟩))
    (fun u => (d.point (a.target (d.selectors ⟨i,u⟩))).sel i) (selector_eq ok i)).1

theorem sel_full (ok : d.Fits) (i : I) (eq : (a.sel i).card = d.J i) :
    ∀ u, a.on (d.selectors ⟨i,u⟩) := by
  rw [a.unpack_card] at eq
  exact (remaining (fun u => a.on (d.selectors ⟨i,u⟩))
    (fun u => (d.point (a.target (d.selectors ⟨i,u⟩))).sel i) (selector_eq ok i)).2 eq

#print axioms gate_lower
#print axioms gate_full
#print axioms sel_lower
#print axioms sel_full

end E1189.Construct.Data.Against

