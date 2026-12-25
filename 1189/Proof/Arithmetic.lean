import Mathlib.Algebra.BigOperators.Ring.Finset
import Incidence
import Contraction

/-!
# An arithmetic formula for the count and least largest modulus

The arithmetic inputs are projections of subsets of a single period.
The formula takes no list of candidate sets of moduli or assignments.
`coeff` and the mathematical covering predicate occur in the proof
only. Computing the expression can still be very expensive.
-/

namespace E1189.Contraction
open Finset

def rowOf (T : Finset ℕ) : Row :=
  fun d => (d:ℤ) - (T.image (fun i => i % d)).card

def incidenceForm (X : Finset ℕ) : Form where
  toFun F := ∑ T ∈ X.powerset, (-1:ℤ)^T.card * F (rowOf T)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, sum_add_distrib]

theorem incidence_coeff (X S : Finset ℕ) :
    coeff (incidenceForm X) S = Incidence.count S X := by rfl

def delta (U : Finset ℕ) (P : Form) : Form where
  toFun F := ∑ d ∈ U, ((changeAt P d 1) F - (changeAt P d 0) F)
  map_zero' := by simp
  map_add' := by
    intro F G
    simp only [map_add, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring

theorem delta_coeff (U S : Finset ℕ) (P : Form) :
    coeff (delta U P) S =
      ∑ d ∈ U, if d ∈ S then coeff P (S.erase d) else 0 := by
  change ∑ d ∈ U, (coeff (changeAt P d 1) S - coeff (changeAt P d 0) S) = _
  refine sum_congr rfl (fun d _ => ?_)
  rw [coeff_change,coeff_change]
  split <;> simp

def bound (U : Finset ℕ) : ℕ := (U.card+1) * ∏ d ∈ U, d

def holes (U : Finset ℕ) := range (period (elems U))

def minimalForm (U : Finset ℕ) : Form :=
  let Q := incidenceForm (holes U)
  gate (delta U Q) (bound U) - gate Q (bound U)

def total (k x : ℕ) : ℤ := degree (minimalForm (pool x)) (pool x) k
def arithmeticMinimum (k : ℕ) : ℕ :=
  ∑ x ∈ range (3 * 2^(k-3)), if total k x = 0 then 1 else 0

theorem limits {U S : Finset ℕ} (hu : Valid U) (hs : S ⊆ U) :
    0 ≤ coeff (incidenceForm (holes U)) S ∧
    coeff (incidenceForm (holes U)) S ≤ ((∏ d ∈ U, d : ℕ) : ℤ) := by
  rw [incidence_coeff]
  have b := Incidence.count_bounds (S := S) (fun i hi => hu i (hs hi)) (holes U)
  refine ⟨b.1,b.2.trans ?_⟩
  have h : (∏ d ∈ S, d) ≤ ∏ d ∈ U, d :=
    prod_le_prod_of_subset_of_one_le' hs (fun i hi _ => Nat.le_of_lt (hu i hi))
  rw [← Nat.cast_prod (R := ℤ) (fun d : ℕ => d) S]
  exact Int.ofNat_le.mpr h

theorem successful {U S : Finset ℕ} (hu : Valid U) (hs : S ⊆ U) :
    0 < coeff (incidenceForm (holes U)) S ↔ Covers S := by
  rw [incidence_coeff]
  exact Incidence.count_pos_iff (fun d hd => hu d (hs hd))
    (period_pos _ (fun d hd => hu d (mem_elems.mp hd)))
    (fun d hd => dvd_period (mem_elems.mpr (hs hd)))

theorem delta_limits {U S : Finset ℕ} (hu : Valid U) (hs : S ⊆ U) :
    0 ≤ coeff (delta U (incidenceForm (holes U))) S ∧
    coeff (delta U (incidenceForm (holes U))) S ≤ bound U := by
  rw [delta_coeff]
  have piece (d : ℕ) := limits hu ((erase_subset d S).trans hs)
  constructor
  · exact sum_nonneg fun d _ => by split; exact (piece d).1; exact le_rfl
  · let v : ℕ := ∏ d ∈ U, d
    calc
      _ ≤ ∑ _d ∈ U, (v:ℤ) := sum_le_sum fun d _ => by
        split
        · exact (piece d).2
        · exact Int.natCast_nonneg _
      _ = (U.card:ℤ) * v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        change _ ≤ (((U.card+1)*v : ℕ) : ℤ)
        exact_mod_cast Nat.mul_le_mul_right v (Nat.le_succ U.card)

theorem delta_zero {U S : Finset ℕ} (hu : Valid U) (hs : S ⊆ U) :
    coeff (delta U (incidenceForm (holes U))) S = 0 ↔
    ∀ d ∈ S, ¬ Covers (S.erase d) := by
  rw [delta_coeff, sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h d hd hc
      have hm := h d (hs hd)
      rw [if_pos hd] at hm
      exact (ne_of_gt ((successful hu ((erase_subset d S).trans hs)).mpr hc)) hm
    · intro h d _
      split
      next hd =>
        have sub := (erase_subset d S).trans hs
        have h1 := (limits hu sub).1
        have h2 := mt (successful hu sub).mp (h d hd)
        omega
      next => rfl
  · intro d _
    split
    · exact (limits hu ((erase_subset d S).trans hs)).1
    · exact le_rfl

theorem minimal_coeff {U S : Finset ℕ} (hu : Valid U) (hs : S ⊆ U) :
    coeff (minimalForm U) S = if check S then scale (bound U) else 0 := by
  have valid : Valid S := fun d hd => hu d (hs hd)
  have b := limits hu hs
  have cb : coeff (incidenceForm (holes U)) S ≤ bound U := by
    apply b.2.trans
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have a := delta_limits hu hs
  rw [minimalForm, coeff_sub, gate_eval _ _ _ a.1 a.2, gate_eval _ _ _ b.1 cb]
  by_cases h : Covers S
  · have ne := ne_of_gt ((successful hu hs).mpr h)
    have iff : (check S = true) ↔ coeff (delta U (incidenceForm (holes U))) S = 0 := by
      rw [check_spec valid, Irred, deletion, delta_zero hu hs]
      simp [valid,h]
    simp only [if_neg ne, sub_zero, iff]
  · have nil : coeff (incidenceForm (holes U)) S = 0 :=
      le_antisymm (le_of_not_gt (mt (successful hu hs).mp h)) b.1
    have nil' := (delta_zero hu hs).mpr (fun d _ hc => h (mono (erase_subset d S) hc))
    have bad : ¬ check S = true := fun p => h ((check_spec valid).mp p).2.1
    rw [if_pos nil', if_pos nil, if_neg bad, sub_self]

theorem total_eq (k x : ℕ) :
    total k x = (countAt k x : ℤ) * scale (bound (pool x)) := by
  have f : familyAt k x = ((pool x).powersetCard k).filter (fun S => check S = true) := by
    ext S
    rw [familyAt_spec, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hi,hk,he⟩
      exact ⟨⟨(pool_spec hi).mpr he, hk⟩,(check_spec hi.1).mpr hi⟩
    · rintro ⟨⟨hs,hk⟩,hc⟩
      have hi := (check_spec (S := S) (fun i h => pool_valid x i (hs h))).mp hc
      exact ⟨hi,hk,(pool_spec hi).mp hs⟩
  rw [total, degree_eq, countAt, f, ← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl (fun S hS => minimal_coeff (pool_valid x) (mem_powersetCard.mp hS).1)

theorem arithmetic_exact (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (arithmeticMinimum k) := by
  have eq : arithmeticMinimum k = sumFormula k := by
    unfold arithmeticMinimum sumFormula maxValue
    refine sum_congr rfl fun x _ => ?_
    simp [total_eq, ne_of_gt (scale_pos (bound (pool x)))]
  rw [eq]
  exact (all_extrema k hk).1

#print axioms minimal_coeff
#print axioms total_eq
#print axioms arithmetic_exact
end E1189.Contraction
