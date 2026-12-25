import JointAll
import JointScan

/-! # The minimum in Erdős problem 1189
The endpoint theorems here do not take any construction as a hypothesis.
The scan has a bound on candidate modulus sets. The residue tests within each
candidate can cost much more. -/
namespace E1189
open Filter Topology Finset

theorem exact_scan (k : ℕ) :
    IsLeast (Largest k) (HeightScan.answer k) ↔ 5 ≤ k := by
  constructor
  · intro h
    obtain ⟨S,irr,e,_⟩ := h.1
    exact e ▸ admissible irr
  intro hk
  rw [HeightScan.answer_eq hk]
  exact exact_minimum k hk

theorem scan_limit :
    Tendsto (fun k : ℕ => (HeightScan.answer k : ℝ) / k)
      atTop (𝓝 (1 / (1 - Real.log 2))) :=
  any_minimum _ (fun k => (exact_scan k).mpr)

theorem full_interval :
    ∀ ε : ℝ, 0 < ε → ε < (1-Real.log 2)/2 →
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ, ε * (x:ℝ) ≤ k → (k:ℝ) ≤ (1-Real.log 2-ε) * (x:ℝ) →
      ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ ∀ d ∈ S, d ≤ x :=
  dense_rows.families.full

#print axioms full_interval
#print axioms minimum_asymptotic
#print axioms exact_scan
#print axioms scan_limit
#print axioms HeightScan.subexponential
#print axioms exact_single
end E1189
