import Density
import Mathlib.Data.Set.Card

/-!
# Enumeration and extremal reciprocal sums for Erdős 1189

All functions ending in At are finite computations. The cap is an
input. The correctness statements for the *unrestricted* quantities use
the explicit hypothesis that this input bounds every set of the given
size. No choice of residues is counted twice because the objects being
enumerated are finite sets of moduli, with a Boolean test for existence
of a covering assignment and for irreducibility.
-/
namespace E1189
open Finset

/-- All irreducible sets of k moduli at most x. -/
def familyAt (k x : ℕ) : Finset (Finset ℕ) :=
  let U := pool x
  (U.powersetCard k).filter (fun S => testAt (elems U) S = true)

/-- Number of sets, irrespective of which assignments realize them. -/
def countAt (k x : ℕ) : ℕ := (familyAt k x).card

/-- Exact rational reciprocal mass of one set. -/
def reciprocal (S : Finset ℕ) : ℚ := ∑ d ∈ S, (1 : ℚ) / d

/-- The two images record the attainable values of the largest
modulus and the reciprocal mass. -/
def maximaAt (k x : ℕ) : Finset ℕ := (familyAt k x).image (fun S => S.sup id)
def massesAt (k x : ℕ) : Finset ℚ := (familyAt k x).image reciprocal

/-- Greatest reciprocal mass, with zero as the empty-family convention. -/
def bestAt (k x : ℕ) : ℚ :=
  if h : (massesAt k x).Nonempty then (massesAt k x).max' h else 0

/-- The mathematical family, without any cutoff. -/
def irreducibles (k : ℕ) : Set (Finset ℕ) := {S | Irred S ∧ S.card = k}

/-- All masses in the unbounded problem, defined independently of the algorithm. -/
def massValues (k : ℕ) : Set ℚ :=
  {r | ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ reciprocal S = r}

theorem familyAt_spec {S : Finset ℕ} {k x : ℕ} :
    S ∈ familyAt k x ↔ Irred S ∧ S.card = k ∧ S.sup id ≤ x := by
  simp only [familyAt, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, count⟩, passed⟩
    have valid : Valid S := fun d hd => pool_valid x d (sub hd)
    have irr := (testAt_spec _ valid).mp passed
    exact ⟨irr, count, (pool_spec irr).mp sub⟩
  · rintro ⟨irr, count, upper⟩
    exact ⟨⟨(pool_spec irr).mpr upper, count⟩, (testAt_spec _ irr.1).mpr irr⟩

theorem countAt_spec (k x : ℕ) :
    countAt k x = {S : Finset ℕ | Irred S ∧ S.card = k ∧ S.sup id ≤ x}.ncard := by
  have eq : (↑(familyAt k x) : Set (Finset ℕ)) =
      {S | Irred S ∧ S.card = k ∧ S.sup id ≤ x} := Set.ext fun _ => familyAt_spec
  rw [← eq, Set.ncard_coe_finset]
  rfl

theorem massesAt_spec {r : ℚ} {k x : ℕ} :
    r ∈ massesAt k x ↔
      ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id ≤ x ∧ reciprocal S = r := by
  rw [massesAt, mem_image]
  constructor
  · rintro ⟨S, inFamily, val⟩
    obtain ⟨irr, count, upper⟩ := familyAt_spec.mp inFamily
    exact ⟨S, irr, count, upper, val⟩
  · rintro ⟨S, irr, count, upper, val⟩
    exact ⟨S, familyAt_spec.mpr ⟨irr, count, upper⟩, val⟩

theorem maximaAt_spec {v k x : ℕ} :
    v ∈ maximaAt k x ↔ v ∈ Largest k ∧ v ≤ x := by
  rw [maximaAt, mem_image]
  constructor
  · rintro ⟨S, inFamily, rfl⟩
    obtain ⟨irr, count, upper⟩ := familyAt_spec.mp inFamily
    exact ⟨⟨S, irr, count, rfl⟩, upper⟩
  · rintro ⟨⟨S, irr, count, rfl⟩, upper⟩
    exact ⟨S, familyAt_spec.mpr ⟨irr, count, upper⟩, rfl⟩

theorem bestAt_isGreatest {k x : ℕ} (nonempty : (massesAt k x).Nonempty) :
    IsGreatest (↑(massesAt k x) : Set ℚ) (bestAt k x) := by
  rw [bestAt, dif_pos nonempty]
  exact ⟨max'_mem _ _, fun r hr => le_max' _ r hr⟩

/-- The empty-family convention is unambiguous. Every nonempty family
has mass at least one by the density theorem. -/
theorem bestAt_zero_iff (k x : ℕ) : bestAt k x = 0 ↔ countAt k x = 0 := by
  by_cases hx : (massesAt k x).Nonempty
  · have pos : 0 < countAt k x := card_pos.mpr (image_nonempty.mp hx)
    have upper : (1 : ℚ) ≤ bestAt k x := by
      obtain ⟨S, irr, _, _, val⟩ := massesAt_spec.mp (bestAt_isGreatest hx).1
      rw [← val]
      exact fraction_bound irr.1 irr.2.1
    have ne : bestAt k x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one upper)
    simp [ne, Nat.ne_of_gt pos]
  · have empty : ¬ (familyAt k x).Nonempty :=
      fun h => hx (h.image reciprocal)
    rw [bestAt, dif_neg hx, countAt, not_nonempty_iff_eq_empty.mp empty, card_empty]
    simp

section Unbounded
variable {k cap : ℕ}

/-- A single bounding theorem converts the cutoff enumeration into
the full mathematical set, element by element. -/
theorem family_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) :
    (↑(familyAt k cap) : Set (Finset ℕ)) = irreducibles k := by
  apply Set.ext
  intro S
  change S ∈ familyAt k cap ↔ Irred S ∧ S.card = k
  rw [familyAt_spec]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,hb S h.1 h.2⟩⟩

theorem irreducibles_finite
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) :
    (irreducibles k).Finite := by
  rw [← family_exact hb]
  exact finite_toSet _

theorem count_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) :
    countAt k cap = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard := by
  change (familyAt k cap).card = (irreducibles k).ncard
  rw [← family_exact hb, Set.ncard_coe_finset]

theorem maxima_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) :
    (↑(maximaAt k cap) : Set ℕ) = Largest k := by
  apply Set.ext
  intro v
  change v ∈ maximaAt k cap ↔ v ∈ Largest k
  rw [maximaAt_spec]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨S, irr, count, rfl⟩ := h
  exact hb S irr count

theorem masses_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) :
    (↑(massesAt k cap) : Set ℚ) = massValues k := by
  apply Set.ext
  intro r
  change r ∈ massesAt k cap ↔ ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ reciprocal S = r
  rw [massesAt_spec]
  constructor
  · rintro ⟨S, irr, count, _, val⟩
    exact ⟨S, irr, count, val⟩
  · rintro ⟨S, irr, count, val⟩
    exact ⟨S, irr, count, hb S irr count, val⟩

theorem best_exact_of_exists
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap)
    (existsSet : ∃ S : Finset ℕ, Irred S ∧ S.card = k) :
    IsGreatest (massValues k) (bestAt k cap) := by
  obtain ⟨S, irr, count⟩ := existsSet
  have mem : reciprocal S ∈ massesAt k cap :=
    massesAt_spec.mpr ⟨S, irr, count, hb S irr count, rfl⟩
  rw [← masses_exact hb]
  exact bestAt_isGreatest ⟨_, mem⟩

theorem best_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) (hk : 5 ≤ k) :
    IsGreatest (massValues k) (bestAt k cap) := by
  obtain ⟨S, irr, count, _⟩ := witness k hk
  exact best_exact_of_exists hb ⟨S, irr, count⟩

theorem best_zero_of_empty
    (empty : ¬ ∃ S : Finset ℕ, Irred S ∧ S.card = k) : bestAt k cap = 0 := by
  rw [bestAt_zero_iff, countAt, card_eq_zero]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨S, hs⟩
  obtain ⟨irr, count, _⟩ := familyAt_spec.mp hs
  exact empty ⟨S, irr, count⟩

/-- A single simultaneous statement of the count, both distributions,
and extremal reciprocal sum, for any proven universal cutoff. -/
theorem distribution_exact
    (hb : ∀ S : Finset ℕ, Irred S → S.card = k → S.sup id ≤ cap) (hk : 5 ≤ k) :
    countAt k cap = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard ∧
      (↑(maximaAt k cap) : Set ℕ) = Largest k ∧
      (↑(massesAt k cap) : Set ℚ) = massValues k ∧
      IsGreatest (massValues k) (bestAt k cap) :=
  ⟨count_exact hb, maxima_exact hb, masses_exact hb, best_exact hb hk⟩

end Unbounded
#print axioms count_exact
#print axioms best_exact
#print axioms best_zero_of_empty
#print axioms bestAt_zero_iff
#print axioms distribution_exact
end E1189

namespace E1189
section Checks
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

/-- Small kernel checks of both the empty and the nonempty cases. -/
theorem distribution4 : countAt 4 6 = 0 ∧ bestAt 4 6 = 0 := by
  constructor <;> decide +kernel

theorem distribution5 : countAt 5 12 = 1 ∧ bestAt 5 12 = 4 / 3 := by
  constructor <;> decide +kernel

#print axioms distribution4
#print axioms distribution5
end Checks
end E1189
