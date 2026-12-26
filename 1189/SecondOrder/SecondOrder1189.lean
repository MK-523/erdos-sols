import SecondCount
import Leading1189
import Catalog1189
import PrimePNT

/-! # Erdős 1189. Second-order asymptotic for the logarithm of the count

All moduli can be given new residues in any test of a proper subset.
The prime sum is controlled by a proved quantitative prime number theorem.
-/
noncomputable section
namespace E1189.Second
open Real Filter Topology Finset Asymptotics

theorem second_order : Formula (fun k : ℕ => log (Results.I k)) tau0 beta0 :=
  conditional PrimeKernel.triangular_error

/-- The main term, first correction, and uniform remainder. -/
theorem explicit_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |log (Results.I k) -
        (4/3)*(√tau0 / √(log k))*k*√(k:ℝ)*
        (1+(-(1/2)*log (log k)+(1/2)*log tau0+11/6-beta0/tau0)/log k)| ≤
      C * ((√tau0 / √(log k)*k*√(k:ℝ))*(log (log k)/log k)^2) :=
  second_order

/-- Normalized limit for the coefficient after the log-log term.
The stronger uniform error in explicit_error implies this limit. -/
theorem coefficient_limit :
    Tendsto (fun k : ℕ =>
      log k * (log (Results.I k) / ((4/3)*(√tau0 / √(log k)*k*√(k:ℝ))) - 1)
        + log (log k)/2) atTop (𝓝 (log tau0/2 + 11/6 - beta0/tau0)) :=
  normalized tau0_pos second_order

/-- Both constants are fixed by convergent series, and the counted family is
spelled out in terms of integer residue classes in the base file Exact. -/
theorem count_result :
    0 < tau0 ∧
    Tendsto (fun n => ∑ j ∈ range n, gain j ^ 2) atTop (𝓝 tau0) ∧
    Tendsto (fun n => ∑ j ∈ range n, gain j ^ 2 * log (gain j)) atTop (𝓝 beta0) ∧
    Formula (fun k : ℕ => log ({S : Finset ℕ | Irred S ∧ S.card = k}.ncard : ℝ))
      tau0 beta0 :=
  ⟨tau0_pos,constant_series.1,constant_series.2,second_order⟩

/-- The logarithmic asymptotic and extrema in the catalog's formulation. -/
theorem catalog_answers :
    (fun k => log (Catalog.count k)) ~[atTop] (fun k => 4/3 * scale tau0 k) ∧
    (∀ k, (∃ M : Finset ℕ, Catalog.irreducible M ∧ M.card = k) →
      IsLeast (Catalog.largest k) (Catalog.extremes k).1 ∧
      IsGreatest (Catalog.largest k) (Catalog.extremes k).2) := by
  refine ⟨?_,Catalog.extremes_spec⟩
  simp_rw [Catalog.count_eq]
  exact leading tau0_pos second_order

#print axioms catalog_answers
#print axioms second_order
#print axioms explicit_error
#print axioms coefficient_limit
#print axioms count_result
#print axioms E1189.Results.direct_error
#print axioms E1189.Results.minimum
#print axioms E1189.minimum_result
end E1189.Second
