import ArithmeticCode
import MaximalDeletion
import SharpRange

namespace E1189.ArithmeticIE
open Finset Narrow Filter
set_option maxHeartbeats 1500000
variable {k U : ℕ}

def acceptedSets (k U : ℕ) :=
  ((candidates U).powersetCard k).filter accepted

def extractHeight (k U : ℕ) :=
  U - Nat.log (radix U) (code U (acceptedSets k U))

def singleSum (k : ℕ) := extractHeight k (12*2^(k-5))

theorem mem_acceptedSets (A : Finset ℕ) :
    A ∈ acceptedSets k U ↔ Irred A ∧ A.card = k ∧ A.sup id ≤ U := by
  rw [acceptedSets,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨s,c⟩,h⟩
    have a := (accepted_iff (validity s)).mp h
    rw [candidates_eq] at s
    exact ⟨a,c,(pool_spec a).mp s⟩
  · rintro ⟨h,c,ub⟩
    rw [candidates_eq]
    exact ⟨⟨(pool_spec h).mpr ub,c⟩,(accepted_iff h.1).mpr h⟩

theorem extract_eq (hk : 5 ≤ k) (up : leastModulus k ≤ U) :
    extractHeight k U = leastModulus k := decode hk up mem_acceptedSets

theorem singleSum_eq (hk : 5 ≤ k) : singleSum k = leastModulus k := by
  obtain ⟨S,irr,c,ub⟩ := witness k hk
  exact extract_eq hk (((exact_minimum k hk).2 ⟨S,irr,c,rfl⟩).trans ub)

theorem singleSum_spec (hk : 5 ≤ k) : IsLeast (Largest k) (singleSum k) := by
  rw [singleSum_eq hk]
  exact exact_minimum k hk

theorem linearCode :
    ∀ᶠ k : ℕ in atTop, extractHeight k (979*k/100) = singleSum k := by
  obtain ⟨K,hK⟩ := Ten.simultaneous
  refine eventually_atTop.mpr ⟨K+5,fun k hk => ?_⟩
  rw [extract_eq (by omega) (hK k (by omega)).minimum,singleSum_eq (by omega)]

#print axioms mem_acceptedSets
#print axioms extract_eq
#print axioms singleSum_spec
#print axioms linearCode
end E1189.ArithmeticIE
