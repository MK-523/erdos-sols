import ExactSize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! # Interpolation of the cross-row count by one-coordinate moves -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
    [DecidableEq I] [LinearOrder P] (d : Data I P Q)

def adjust (R : P → ℕ) : Data I P Q := {d with R := R}

private def stepAt (p : P) (R : P → ℕ) (a : P) := R a + if a = p then 1 else 0

private theorem step_capacity (p : P) (R : P → ℕ) {U : ℕ} (bounded : ∀ a, R a ≤ U) :
    (d.adjust (stepAt p R)).crossCount ≤
      (d.adjust R).crossCount + 2 * (Fintype.card P * U) := by
  let cost (z : P × P) := (if z.1 = p then U else 0) + (if z.2 = p then U else 0)
  have amount : (∑ z : P × P, cost z) = 2 * (Fintype.card P * U) := by
    simp only [Fintype.sum_prod_type,cost,sum_add_distrib]
    simp [two_mul]
    rw [sum_comm]; simp
  have bound : (∑ z : d.Pair, cost z.val) ≤ 2 * (Fintype.card P * U) := by
    rw [← amount]
    exact (Nat.le_add_right _ _).trans_eq (Fintype.sum_subtype_add_sum_subtype
      (fun z : P × P => z.1 < z.2 ∧ d.group z.1 ≠ d.group z.2) cost)
  refine le_trans ?_ (Nat.add_le_add_left bound _)
  change (∑ z : d.Pair, stepAt p R z.val.1 * stepAt p R z.val.2) ≤
    (∑ z : d.Pair, R z.val.1 * R z.val.2) + (∑ z : d.Pair, cost z.val)
  rw [← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨⟨a,b⟩,hab,hg⟩ _
  change a < b at hab
  by_cases ea : a = p
  · subst p
    simp [stepAt,cost,hab.ne',add_mul,bounded]
  by_cases eb : b = p
  · subst p
    simp [stepAt,cost,hab.ne,mul_add,bounded]
  · simp [stepAt,cost,ea,eb]

private theorem step_count (p : P) (R : P → ℕ) {U : ℕ} (bounded : ∀ a, R a ≤ U) :
    (d.adjust (stepAt p R)).count ≤
      (d.adjust R).count + 2 * (Fintype.card P * U) := by
  have sub : (∑ a, (d.p a - stepAt p R a)) ≤ ∑ a, (d.p a - R a) :=
    sum_le_sum fun a _ => Nat.sub_le_sub_left (Nat.le_add_right _ _) _
  have same (S : P → ℕ) : (d.adjust S).count =
      d.F + (∑ i, (d.H i - d.J i)) + (∑ b, (d.q b - d.r b)) +
      (∑ a, (d.p a - S a)) + (∑ a, ∑ b, (d.r b - 1) * d.t a b) +
      (d.adjust S).crossCount := rfl
  rw [same,same]
  have := d.step_capacity p R bounded
  omega

/-- Stop immediately below the requested target. No monotonicity assumption
on the count is needed. The bound only uses the cost of a single move. -/
theorem coarseTune {k offset U : ℕ} {cap : P → ℕ}
    (le : ∀ p, d.R p ≤ cap p) (high : ∀ p, cap p ≤ U)
    (lo : offset + d.count ≤ k) (hi : k ≤ offset + (d.adjust cap).count) :
    ∃ R : P → ℕ, (∀ p, d.R p ≤ R p) ∧ (∀ p, R p ≤ cap p) ∧
      offset + (d.adjust R).count ≤ k ∧
      k ≤ offset + (d.adjust R).count + 2 * (Fintype.card P * U) := by
  let reached (n : ℕ) := ∃ R : P → ℕ, (∀ p, d.R p ≤ R p) ∧ (∀ p, R p ≤ cap p) ∧
      offset + (d.adjust R).count ≤ k ∧ (∑ p, (cap p - R p)) = n
  have possible : ∃ n, reached n := ⟨_,d.R,fun _ => le_rfl,le,lo,rfl⟩
  obtain ⟨R,low,upper,valid,hn⟩ := Nat.find_spec possible
  refine ⟨R,low,upper,valid,?_⟩
  by_contra! gap
  obtain ⟨p,hp⟩ : ∃ p, R p < cap p := by
    by_contra! e
    have eq : R = cap := funext fun p => Nat.le_antisymm (upper p) (e p)
    rw [eq] at gap
    omega
  have rise (a : P) : R a ≤ stepAt p R a := Nat.le_add_right _ _
  have next : ∀ a, stepAt p R a ≤ cap a := by
    intro a
    by_cases e : a = p
    · subst a; simpa [stepAt] using (Nat.succ_le_of_lt hp)
    · simpa [stepAt,e] using upper a
  have move := d.step_count p R (fun a => (upper a).trans (high a))
  have new : reached (∑ a, (cap a - stepAt p R a)) :=
    ⟨stepAt p R,fun a => (low a).trans (rise a),next,by omega,rfl⟩
  apply not_lt_of_ge (Nat.find_min' possible new)
  rw [← hn]
  apply sum_lt_sum (fun a _ => Nat.sub_le_sub_left (rise a) _)
  refine ⟨p,mem_univ _,?_⟩
  change cap p - stepAt p R p < cap p - R p
  rw [stepAt, if_pos rfl]
  exact Nat.sub_lt_sub_left hp (Nat.lt_succ_self _)

#print axioms coarseTune
end E1189.Construct.Data
