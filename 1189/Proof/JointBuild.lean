import JointTotal
import JointPlanRowCount
import BaseDensePlanFactors
import DenseConcreteSchedule
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint Chain Construct.Data Construct.Data.WideBase
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}
namespace Data


variable (v : Wiring m) (a : Data m v.E P₀ n) (hb : Numeric.threshold s (K₀ s) ≤ b)
local notation "ρ" => (v.plan a.base hb a.frame a.full a.std a.part)
local notation "stock" => (stockAt (expo (b^s.d)) (ns v.E (b^s.d)) x)


theorem build
    (supply : ∀ r ∈ Chain.rows (ρ).factor, (Chain.labels (ρ).factor r).card ≤ (stock r).card) :
    Nonempty (Sharp.Rows x (SharpFill.actual (Dense.rows m) (v.overhead (family s))
      (positions s b) (copies m) n)) := by
  let i : Fin (count s) := ⟨0,by have := enough_groups s; omega⟩
  have sel : Fintype.card ((ρ).LS i) = v.H (.inl i) - N s b i.val := by
    rw [Fintype.card_fin]
    exact congrArg (· - N s b i.val) (v.selector_size (.inl i))
  have room : (BaseDense.pinned v.E (b^s.d)).card ≤
      (Chain.labels (ρ).factor (v.H (.inl i))).card := by
    apply le_trans _ ((ρ).large_room i ((ρ).factor_left i))
    rw [sel]
    exact v.pinned_room (.inl i) (group_large a.base i)
  obtain ⟨must,pins,allowed,slots⟩ := (ρ).pins _ room stock (v.pinned_fit (.inl i) a.base)
  exact ⟨{
    J := (ρ).Coord
    A := (ρ).Label
    lengths := (ρ).lengths
    axes := (ρ).axes
    used := a.usable v hb
    large := (ρ).lengths_gt
    localTests := a.localTests v hb
    ns := ns v.E (b^s.d)
    e := expo (b^s.d)
    bound := 2*b^s.d
    base := v.base a.base
    apart := v.apart a.base hb a.frame a.full a.std a.part
    must := must
    pins := fun _ hn => pins _ (BaseDense.pinned_contains hn)
    supply := allowed
    slots := slots
    capacity := supply
    size := a.total v hb }⟩

#print axioms build
end Data
end E1189.Dense.Concrete
