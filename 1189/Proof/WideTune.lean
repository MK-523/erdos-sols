import SimpleTuneBase

/-! # Exact interpolation when the unique medium axis has two surviving values -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
    [DecidableEq I] [LinearOrder P] (d : Data I P Unit)

private def increase (T : Finset P) (n : ℕ) (p : P) (b : Unit) :=
  d.t p b + if p ∈ T then n else 0

private theorem increase_gain (hr : d.r () = 2) (T : Finset P) (n : ℕ) :
    (d.vary (d.increase T n)).count = d.count + T.card * n := by
  have gain : (∑ a, ∑ b, (d.r b - 1) * d.increase T n a b) =
      (∑ a, ∑ b, (d.r b - 1) * d.t a b) + T.card * n := by
    simp [hr,increase,sum_add_distrib]
  have eq (t : P → Unit → ℕ) : (d.vary t).count =
      d.F + (∑ i, (d.H i - d.J i)) + (∑ b, (d.q b - d.r b)) +
      (∑ a, (d.p a - d.R a)) + (∑ a, ∑ b, (d.r b - 1) * t a b) +
      d.crossCount := rfl
  rw [eq,gain,count]
  omega

private theorem space_bound {u : ℕ} {T : Finset P} (hu : 2 ≤ u)
    (hP : Fintype.card P ≤ u^1193) (hs : u^801 ≤ T.card) :
    2 * (Fintype.card P * u^398) ≤ T.card * u^791 := by
  calc
    _ ≤ u * (u^1193 * u^398) := Nat.mul_le_mul hu (Nat.mul_le_mul_right _ hP)
    _ = u^801 * u^791 := by rw [← pow_add,← pow_succ',← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

private theorem step_bound {u : ℕ} (hu : 2 ≤ u) : 1 + u^791 + 1 ≤ u^796 := by
  have ge : 2 ≤ u^791 := hu.trans (Nat.le_self_pow (by decide) _)
  have step : 2 * u^791 ≤ u^792 :=
    (Nat.mul_le_mul_right _ hu).trans_eq (pow_succ' _ 791).symm
  exact le_trans (by omega : 1 + u^791 + 1 ≤ u^792)
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem wideTune {u offset k : ℕ} {cap : P → ℕ}
    (hu : 2 ≤ u) (hr : d.r () = 2) (_ht : ∀ p, d.t p () ≤ 1)
    (hts : ∃ T : Finset P, (∀ p ∈ T, d.t p () = 1) ∧ u^801 ≤ T.card)
    (hP : Fintype.card P ≤ u^1193) (le : ∀ p, d.R p ≤ cap p)
    (high : ∀ p, cap p ≤ u^398) (lo : offset + d.count ≤ k)
    (hi : k ≤ offset + (d.adjust cap).count) :
    ∃ (R : P → ℕ) (t : P → Unit → ℕ), (∀ p, d.R p ≤ R p) ∧
      (∀ p, R p ≤ cap p) ∧ (∀ p, d.t p () ≤ t p ()) ∧
      (∀ p, t p () ≤ d.t p () * u^796) ∧ offset + ((d.adjust R).vary t).count = k := by
  obtain ⟨T,hT,hcard⟩ := hts
  obtain ⟨R,hl,hh,v,w⟩ := d.coarseTune le high lo hi
  have h : (d.adjust R).Bracket (d.increase T (u^791)) () T offset k := by
    refine ⟨fun _ _ => Nat.le_add_right _ _,v,?_,?_,?_,hr⟩
    · change k ≤ offset + ((d.adjust R).vary ((d.adjust R).increase T (u^791))).count
      rw [(d.adjust R).increase_gain hr]
      have cap' := space_bound hu hP hcard
      omega
    · rintro ⟨⟩; exact hr.ge
    · rintro ⟨⟩
      change d.r () - 1 ≤ T.card
      have pos : 1 ≤ u^801 := Nat.one_le_pow _ u (by omega)
      rw [hr]
      exact pos.trans hcard
  obtain ⟨t,tlo,thi,eq⟩ := tune h
  refine ⟨R,t,hl,hh,fun p => tlo p (),?_,eq⟩
  intro p
  refine (thi p ()).trans ?_
  by_cases h : p ∈ T
  · simpa [bump,increase,h,hT p h] using step_bound hu
  · have pw : 1 ≤ u^796 := Nat.one_le_pow _ u (by omega)
    have mul := Nat.mul_le_mul_left (d.t p ()) pw
    simpa [bump,increase,h] using mul

#print axioms wideTune
end E1189.Construct.Data
