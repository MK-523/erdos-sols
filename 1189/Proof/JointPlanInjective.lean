import JointPlanCapacity
import Allocate

/-! # Recovering the support from the outside product -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)
open Chain

variable (cop : ∀ i j, i ≠ j → (c.lengths i).Coprime (c.lengths j))
include cop

theorem prod_inj : Function.Injective (fun S : Finset c.Coord => ∏ i ∈ S, c.lengths i) := by
  have sub {S T : Finset c.Coord} (e : (∏ i ∈ S, c.lengths i) = ∏ i ∈ T, c.lengths i) :
      S ⊆ T := by
    intro i hi
    by_contra h
    have hc : (c.lengths i).Coprime (∏ j ∈ T, c.lengths j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => cop i j (by rintro rfl; contradiction)
    exact (c.lengths_gt i).ne' (hc.eq_one_of_dvd (e ▸ dvd_prod_of_mem c.lengths hi))
  exact fun _ _ e => Subset.antisymm (sub e) (sub e.symm)

theorem moduli_eq {l k : c.Label} : Moduli c.lengths c.axes l = Moduli c.lengths c.axes k ↔
    c.axes l = c.axes k :=
  ⟨fun h => c.prod_inj cop h,fun h => congrArg (fun s => ∏ i ∈ s, c.lengths i) h⟩

theorem labels_eq (l : c.Label) :
    labels (Moduli c.lengths c.axes) (Moduli c.lengths c.axes l) =
      univ.filter (fun k => c.axes k = c.axes l) := by
  ext k
  simp only [in_labels,c.moduli_eq cop,mem_filter,mem_univ,true_and]

variable (hm : 2 ≤ m) (hd : 1 ≤ d) {o : ℕ}
  (gate : Fintype.card c.Gates ≤ o) (ls : ∀ i, Fintype.card (c.LS i) ≤ o)
  (ms : ∀ j, Fintype.card (c.MS j) ≤ o)
  (large : ∀ i, c.p i ≤ o) (small : ∀ i, c.q i ≤ o)
  (extras : Fintype.card (Point c.G) * R ≤ o)

include hm hd gate ls ms large small extras in
theorem capacity_rows (U : ℕ → ℕ)
    (fit : ∀ l, (∀ i, l ≠ c.cr i) → o ≤ U (Moduli c.lengths c.axes l))
    (cross : ∀ l : ↥b.labels,
      (b.labels.filter fun t => b.lg t = b.lg l.val ∧ b.medium t = b.medium l.val).card ≤
        U (Moduli c.lengths c.axes (c.cr l))) :
    ∀ r ∈ rows (Moduli c.lengths c.axes), (labels (Moduli c.lengths c.axes) r).card ≤ U r := by
  intro r hr
  obtain ⟨l,_,rfl⟩ := mem_image.mp hr
  rw [c.labels_eq cop]
  exact c.capacity hm hd gate ls ms large small extras (fun S => U (∏ i ∈ S, c.lengths i))
    fit cross (c.axes l)

#print axioms prod_inj
#print axioms labels_eq
#print axioms capacity_rows
end E1189.Joint.Plan
