import BaseDensePlanAxis
import BaseDensePlanFactors
import JointPlanRowCount

/-! # Product and label bounds for every ordinary row -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring
variable (v : Wiring m) {B : Book (I s b) (Q m)}
    (h : s.At b x) (hb : Numeric.threshold s (K₀ s) ≤ b)
    (z : B.Frame (N s b) s.D)
    (full : z.G = range (count s))
    (std : ∀ w j (hj : j < count s), z.sel w j = ⟨⟨j,hj⟩,w j⟩)
    (part : ∀ j i, ∃ l ∈ B.labels, j ∈ B.md l ∧ B.pick l j = i)
local notation "ρ" => (v.plan h hb z full std part)


theorem counts (s : Scale t) : 2 ≤ count s ∧ 1 ≤ Aux.digits s.r s.c := by
  have := s.bounds
  unfold count Aux.digits
  omega

include h in
theorem big_max (i : I s b) : p s b i ≤ b^(s.r-s.c) :=
  (mem_Ioc.mp (mem_filter.mp (p_range h.base i)).1).2

include h in
theorem mid_max (i : Sigma (Q m)) : q m i ≤ b^(s.r-s.c) := by
  have := s.bounds
  exact (mem_Ioc.mp (mem_filter.mp (q_mem m i)).1).2.trans
    (Nat.pow_le_pow_right h.pos (by omega : s.c ≤ s.r-s.c))

include h in
theorem ordinary_pay {p a : ℕ} (hp : p ≤ b^(s.r-s.c)) (ha : a ≤ b) :
    p*a ≤ b^s.r := by
  have := s.bounds
  apply (Nat.mul_le_mul hp ha).trans
  rw [←pow_succ]
  exact Nat.pow_le_pow_right h.pos (by omega)

theorem product (l : (ρ).Label) (ordinary : ∀ i, l ≠ (ρ).cr i) : (ρ).factor l ≤ b^s.r := by
  have := s.bounds
  have up := Nat.pow_le_pow_right h.pos (by omega : s.r-s.c/2 ≤ s.r)
  rcases l with g|⟨i,l⟩|⟨j,l⟩|⟨i,l⟩|⟨i,l⟩|l|l
  · change (ρ).factor ((ρ).gt g) ≤ _
    rw [Plan.factor_gate]
    exact v.gate_bound.trans (Nat.le_self_pow (by omega) _)
  · change (ρ).factor ((ρ).sl ⟨i,l⟩) ≤ _
    rw [Plan.factor_left]
    exact (v.selector_scale (.inl i)).trans up
  · change (ρ).factor ((ρ).sm ⟨j,l⟩) ≤ _
    rw [Plan.factor_right]
    exact (v.selector_scale (.inr j)).trans up
  · apply ((ρ).factor_big i l h.pos _).trans (ordinary_pay h (big_max h i) le_rfl)
    intro a
    cases a with
    | none => exact v.most _ (v.mem_E (.inl i.1))
    | some a => exact v.most _ (v.mem_E (.inr (.inl i.1,a)))
  · apply ((ρ).factor_med i l h.pos _).trans (ordinary_pay h (mid_max h i) le_rfl)
    exact fun j => v.most _ (v.mem_E (.inr (.inr i.1,j)))
  · change (ρ).factor ((ρ).ex l) ≤ _
    rw [Plan.factor_extra]
    exact ordinary_pay h (big_max h ((ρ).ep l)) v.gate_bound
  exact (ordinary l rfl).elim

theorem gate_labels : Fintype.card (ρ).Gates ≤ b^(s.r-s.c/2) := by
  have := s.bounds
  rw [Fintype.card_fin]
  apply le_trans _ (v.gate_bound.trans (Nat.le_self_pow (by omega : s.r-s.c/2 ≠ 0) _))
  exact prod_le_prod' (fun i _ => Nat.sub_le (v.gate i) 1)

theorem left_labels (i : Fin (count s)) : Fintype.card ((ρ).LS i) ≤ b^(s.r-s.c/2) := by
  rw [Fintype.card_fin]
  exact (Nat.sub_le _ _).trans ((v.selector_size (.inl i)).le.trans (v.selector_scale _))

theorem right_labels (j : J m) : Fintype.card ((ρ).MS j) ≤ b^(s.r-s.c/2) := by
  rw [Fintype.card_fin]
  exact (Nat.sub_le _ _).trans ((v.selector_size (.inr j)).le.trans (v.selector_scale _))

theorem extra_labels : Fintype.card (Extra.Point (ρ).G) * b^s.τ ≤ b^(s.r-s.c/2) := by
  have := s.bounds
  have := Numeric.scale_info s
  apply (Nat.mul_le_mul_right _ (v.points.le.trans v.gate_bound)).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right h.pos (by omega)

#print axioms product
#print axioms left_labels
end Wiring
end E1189.Dense.Concrete
