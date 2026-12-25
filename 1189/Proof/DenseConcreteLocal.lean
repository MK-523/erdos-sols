import DenseConcreteHeight
import BaseDensePlanAxis

/-! # Unconditional local coverage and necessity for the chosen schedule -/
noncomputable section
namespace E1189.Dense.Concrete.Data
open Finset SharpTail Joint Sharp Chain
open scoped Classical
set_option maxHeartbeats 3200000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}
variable (a : Data m E P₀ n) (v : Wiring m) (hb : Numeric.threshold s (K₀ s) ≤ b)
local notation "ρ" => (v.plan a.base hb a.frame a.full a.std a.part)

theorem plan_bounds : (ρ).Bounds x (b^s.β) (2*s.r) (Numeric.power s)
    (fun i => Numeric.lo s (p s b i)) := by
  refine ⟨Wiring.parameters a.base hb (Nat.le_succ _) a.layout a.supports_cap,
    Wiring.room a.base hb a.frame a.full,Wiring.limits a.base hb a.frame a.full,
    v.wide a.base hb a.frame a.full a.std a.part,?_⟩
  exact a.volume_cap (ρ) rfl

theorem localTests : CoordinateData (ρ).lengths (ρ).axes :=
  (ρ).localTests (a.plan_bounds v hb) a.complete (v.cop a.base hb a.frame a.full a.std a.part)

#print axioms plan_bounds
#print axioms localTests
end E1189.Dense.Concrete.Data
