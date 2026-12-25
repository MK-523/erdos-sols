import Narrow
import ArithmeticIE
/-! # An exact finite arithmetic expression for the minimum at every k ≥ 5.
Each assignment sum tests the full period even after any one deletion.
The formula uses no minimization and no tests on integers outside the periods.
It is far slower than `Narrow.answer`. -/
namespace E1189.ArithmeticIE
open Finset Narrow
set_option maxHeartbeats 1300000
variable {A : Finset ℕ} {k x : ℕ}

def basePeriod (x : ℕ) := period (elems (candidates x))

def erased (x : ℕ) (A : Finset ℕ) : ℤ :=
  ∑ d ∈ A, T (basePeriod x) (A.erase d)

def included (x : ℕ) (A : Finset ℕ) : Prop :=
  0 < T (basePeriod x) A ∧ erased x A = 0

instance decIncluded (x : ℕ) (A : Finset ℕ) : Decidable (included x A) := by
  unfold included
  infer_instance

def census (x k : ℕ) : ℕ :=
  ∑ A ∈ (candidates x).powersetCard k, if included x A then 1 else 0

def formula (k : ℕ) : ℕ :=
  ∑ x ∈ range (12 * 2^(k-5)), if census x k = 0 then 1 else 0

theorem validity (sub : A ⊆ candidates x) : Valid A := by
  rw [candidates_eq] at sub
  exact fun _ hd => pool_valid _ _ (sub hd)

theorem period_big (x : ℕ) : 0 < basePeriod x := by
  apply period_pos
  exact fun d hd => validity (x:=x) Subset.rfl d (mem_elems.mp hd)

theorem divides (sub : A ⊆ candidates x) : ∀ d ∈ A, d ∣ basePeriod x :=
  fun _ hd => dvd_period (mem_elems.mpr (sub hd))

theorem included_iff (sub : A ⊆ candidates x) : included x A ↔ Irred A := by
  have valid := validity sub
  have incl (d : ℕ) := (erase_subset d A).trans sub
  have nn (d : ℕ) (_ : d ∈ A) := T_nonneg (L:=basePeriod x) (validity (incl d))
  rw [included,T_pos (period_big x) valid (divides sub),erased,
    sum_eq_zero_iff_of_nonneg nn,Irred,deletion]
  simp_rw [fun d => T_zero (period_big x) (validity (incl d)) (divides (incl d))]
  exact ⟨fun h => ⟨valid,h⟩,fun h => h.2⟩

theorem census_eq (x k : ℕ) :
    census x k = (((candidates x).powersetCard k).filter (included x)).card := by
  rw [census,← sum_filter]
  simp

theorem counted (x k : ℕ) :
    A ∈ (((candidates x).powersetCard k).filter (included x)) ↔
      Irred A ∧ A.card = k ∧ A.sup id ≤ x := by
  rw [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨h,c⟩,ok⟩
    have t := (included_iff h).mp ok
    rw [candidates_eq] at h
    exact ⟨t,c,(pool_spec t).mp h⟩
  · rintro ⟨t,c,h⟩
    have sub : A ⊆ candidates x := by rw [candidates_eq];exact (pool_spec t).mpr h
    exact ⟨⟨sub,c⟩,(included_iff sub).mpr t⟩

theorem census_zero (hk : 5 ≤ k) : census x k = 0 ↔ x < leastModulus k := by
  have h := exact_minimum k hk
  rw [census_eq,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro hneg
    by_contra! le
    obtain ⟨S,hs,sz,eq⟩ := h.1
    exact hneg S ((counted _ _).mpr ⟨hs,sz,eq.trans_le le⟩)
  · intro low S hs
    obtain ⟨hi,sz,ub⟩ := (counted _ _).mp hs
    exact low.not_ge ((h.2 ⟨S,hi,sz,rfl⟩).trans ub)

theorem formula_eq (hk : 5 ≤ k) : formula k = leastModulus k := by
  obtain ⟨A,ha,sz,ub⟩ := witness k hk
  have le : leastModulus k ≤ 12 * 2^(k-5) := ((exact_minimum k hk).2 ⟨A,ha,sz,rfl⟩).trans ub
  have f : ((range (12 * 2^(k-5))).filter fun x => census x k = 0) =
      range (leastModulus k) := by
    ext x
    rw [mem_filter,mem_range,mem_range,census_zero hk]
    omega
  rw [formula,← sum_filter,f]
  simp

theorem formula_spec (hk : 5 ≤ k) : IsLeast (Largest k) (formula k) := by
  rw [formula_eq hk]
  exact exact_minimum k hk

#print axioms counted
#print axioms formula_spec
end E1189.ArithmeticIE
