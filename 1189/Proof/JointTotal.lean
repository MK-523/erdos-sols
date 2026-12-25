import DenseConcreteLocal
import DenseConcreteCount
import JointCross
import JointPlanInjective
import SharpReduction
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

theorem enough_groups (s : Scale t) : 2 ≤ count s := by
  have := s.bounds
  have := s.ample
  have := s.middle
  have := s.tol
  have := s.floor
  unfold count
  omega

theorem usable : ∀ l, ((ρ).axes l).Nonempty :=
  (ρ).axes_nonempty (enough_groups s) (by unfold Aux.digits; omega)

theorem total : Digits.count (expo (b^s.d)) (ns v.E (b^s.d)) + Fintype.card (ρ).Label =
    SharpFill.actual (Dense.rows m) (v.overhead (family s)) (positions s b) (copies m) n := by
  rw [v.size,←Nat.add_assoc,←a.label_count]
  rfl

theorem capacity_large (bound : BaseDense.scale s.d s.r ≤ b) :
    ∀ l : ↥a.book.labels,
      (a.book.labels.filter fun t => a.book.lg t = a.book.lg l.val ∧
        a.book.medium t = a.book.medium l.val).card ≤ (stock (Moduli (ρ).lengths (ρ).axes ((ρ).cr l))).card :=
  a.cross bound v.small (ρ) rfl rfl

#print axioms total
#print axioms capacity_large
end Data
end E1189.Dense.Concrete
