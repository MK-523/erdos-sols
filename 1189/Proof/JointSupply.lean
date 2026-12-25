import BaseDensePlanOrdinary

/-! # Concrete capacity for every row, including the reserved powers -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 400000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring
variable (v : Wiring m) {B : Book (I s b) (Q m)}
    (h : s.At b x) (hb : Numeric.threshold s (K₀ s) ≤ b)
    (z : B.Frame (N s b) s.D)
    (full : z.G = range (count s))
    (std : ∀ w j (hj : j < count s), z.sel w j = ⟨⟨j,hj⟩,w j⟩)
    (part : ∀ j i, ∃ l ∈ B.labels, j ∈ B.md l ∧ B.pick l j = i)
local notation "ρ" => (v.plan h hb z full std part)

open Chain Construct.Data Construct.Data.WideBase

theorem compare_filter {Y : Type} {S : Finset Y} {p : Y → Prop}
    {d₁ d₂ : DecidablePred p} {n : ℕ} (h : (@Finset.filter Y p d₁ S).card ≤ n) :
    (@Finset.filter Y p d₂ S).card ≤ n := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

theorem capacity (hscale : BaseDense.scale s.d s.r ≤ b)
    (cross : ∀ l : ↥B.labels,
      (B.labels.filter fun t => B.lg t = B.lg l.val ∧ B.medium t = B.medium l.val).card ≤
        (stockAt (expo (b^s.d)) (ns v.E (b^s.d)) x ((ρ).factor ((ρ).cr l))).card) :
    ∀ r ∈ Chain.rows (ρ).factor, (Chain.labels (ρ).factor r).card ≤
      (stockAt (expo (b^s.d)) (ns v.E (b^s.d)) x r).card := by
  have cap := Nat.pow_le_pow_right h.pos (by omega : s.r-s.c ≤ s.r-s.c/2)
  refine (ρ).capacity_rows (cop v h hb z full std part)
    (counts s).1 (counts s).2 (gate_labels v h hb z full std part)
    (left_labels v h hb z full std part) (right_labels v h hb z full std part)
    (fun i => (big_max h i).trans cap) (fun i => (mid_max h i).trans cap)
    (extra_labels v h hb z full std part)
    (fun r => (stockAt (expo (b^s.d)) (ns v.E (b^s.d)) x r).card) ?_ (fun l => compare_filter (cross l))
  intro l ordinary
  have pos : 0 < (ρ).factor l := prod_pos fun i _ => (ρ).lengths_pos i
  exact h.ordinary_stock hscale v.small pos (product v h hb z full std part l ordinary)

#print axioms capacity
end Wiring
end E1189.Dense.Concrete
