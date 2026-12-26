import Binary1189
import SecondOrder1189
import Divisors
import ReciprocalFormula
import Mathlib.NumberTheory.Divisors

/-! Cross-check the results in one environment. The two additional statements use
the real supremum and filtered divisors as in the Formal Conjectures catalog. -/
noncomputable section
namespace E1189.Publication
open Finset

def realMasses (k : ℕ) : Set ℝ :=
  {s | ∃ M : Finset ℕ, Catalog.irreducible M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

theorem cast_mass (M : Finset ℕ) :
    (reciprocal M : ℝ) = ∑ m ∈ M, (m : ℝ)⁻¹ := by
  simp [reciprocal, one_div]

theorem greatest_real (k : ℕ) (hk : 5 ≤ k) :
    IsGreatest (realMasses k) (Contraction.directMass k : ℝ) := by
  have h := Contraction.direct_mass k hk
  obtain ⟨S,hs,hk',he⟩ := h.1
  constructor
  · exact ⟨S,(Catalog.same S).mpr hs,hk',by rw [← he, cast_mass]⟩
  · rintro _ ⟨T,ht,htk,rfl⟩
    rw [← cast_mass]
    have le : reciprocal T ≤ Contraction.directMass k :=
      h.2 ⟨T,(Catalog.same T).mp ht,htk,rfl⟩
    exact_mod_cast le

theorem reciprocal_sup (k : ℕ) (hk : 5 ≤ k) :
    sSup (realMasses k) = (Contraction.directMass k : ℝ) :=
  (greatest_real k hk).csSup_eq

theorem divisor_example {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Catalog.irreducible ((p*2^(p-1)).divisors.filter (1 < ·)) := by
  have hn : p*2^(p-1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos (by positivity))
  have he : (p*2^(p-1)).divisors.filter (1 < ·) = sunDivisors p := by
    ext d
    rw [mem_filter,Nat.mem_divisors,sunDivisors_spec hp d]
    exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2,hn⟩,h.1⟩⟩
  rw [he,Catalog.same]
  exact sun_family hp ho

theorem divisor_infinite :
    {n : ℕ | Catalog.irreducible (n.divisors.filter (1 < ·))}.Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := hf.bddAbove
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (n+3)
  have le : p*2^(p-1) ≤ n := hn (show p*2^(p-1) ∈
    {n : ℕ | Catalog.irreducible (n.divisors.filter (1 < ·))} from
      divisor_example hprime (by omega))
  have gt : p ≤ p*2^(p-1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega

#print axioms Catalog.same
#print axioms Catalog.recurrence_limit
#print axioms Second.catalog_answers
#print axioms Second.explicit_error
#print axioms Second.coefficient_limit
#print axioms Binary.exact_all
#print axioms Binary.relative_error
#print axioms Binary.equivalent
#print axioms Binary.finite_error
#print axioms greatest_real
#print axioms reciprocal_sup
#print axioms divisor_example
#print axioms divisor_infinite
end E1189.Publication
