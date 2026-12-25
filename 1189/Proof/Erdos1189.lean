import Divisors
import Distribution
import Values

/-! # Exact finite evaluations in the original integer formulation

All input bounds below are proved within the project. In particular
the exact counting and optimization statements have no cutoff hypothesis.
For computational purposes leastModulus halts as soon as it succeeds.
The formula by summation is an alternative that evaluates all cutoffs.
-/
namespace E1189
open Finset

def maxValue (k : ℕ) := 3*2^(k-3)
def numberOfSets (k : ℕ) := countAt k (maxValue k)
def maxReciprocal (k : ℕ) := bestAt k (maxValue k)
def sumFormula (k : ℕ) :=
  ∑ x ∈ range (maxValue k), if countAt k x = 0 then 1 else 0

theorem universal_bound (k : ℕ) :
    ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ maxValue k := by
  rintro S h rfl
  exact maximum_bound h

theorem exact_count (k : ℕ) :
    numberOfSets k = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard :=
  count_exact (universal_bound k)

theorem exact_family (k : ℕ) :
    (↑(familyAt k (maxValue k)) : Set (Finset ℕ)) = irreducibles k :=
  family_exact (universal_bound k)

theorem exact_mass (k : ℕ) (hk : 5 ≤ k) :
    IsGreatest (massValues k) (maxReciprocal k) :=
  best_exact (universal_bound k) hk

theorem countZero {k : ℕ} (hk : 5 ≤ k) (x : ℕ) :
    countAt k x = 0 ↔ x < leastModulus k := by
  have hl := exact_minimum k hk
  rw [countAt,card_eq_zero,←not_nonempty_iff_eq_empty]
  constructor
  · intro hn
    by_contra hg
    obtain ⟨S,hs,hc,he⟩ := hl.1
    exact hn ⟨S,familyAt_spec.mpr ⟨hs,hc,he ▸ Nat.le_of_not_lt hg⟩⟩
  · rintro h ⟨S,hs⟩
    obtain ⟨hi,hc,hb⟩ := familyAt_spec.mp hs
    exact (not_le_of_gt h) ((hl.2 (show S.sup id ∈ Largest k from ⟨S,hi,hc,rfl⟩)).trans hb)

theorem formula_eq {k : ℕ} (hk : 5 ≤ k) : sumFormula k = leastModulus k := by
  have h : leastModulus k ≤ maxValue k :=
    (exact_minimum k hk).2 (exact_maximum k hk).1
  have hr : (range (maxValue k)).filter (fun x => countAt k x = 0) =
      range (leastModulus k) := by
    ext x
    simp only [mem_filter,mem_range,countZero hk]
    omega
  rw [sumFormula,←Finset.sum_filter,hr]
  simp

theorem all_extrema (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (sumFormula k) ∧
    IsGreatest (Largest k) (maxValue k) ∧
    IsGreatest (massValues k) (maxReciprocal k) ∧
    numberOfSets k = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard := by
  rw [formula_eq hk]
  exact ⟨exact_minimum k hk,exact_maximum k hk,exact_mass k hk,exact_count k⟩

#print axioms all_extrema
#print axioms exact_family
#print axioms infinitely_many_divisors
end E1189

