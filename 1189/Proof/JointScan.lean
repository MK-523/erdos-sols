import JointEntropy
/-! # An exact scan with a subexponential number of modulus sets tested
The height is increased by one, and the expensive predicate is applied only at the
set's own height. The estimate counts calls to the predicate, not its internal work. -/
namespace E1189.HeightScan
open Finset Narrow SharpPool Filter
set_option maxHeartbeats 1400000
variable {x y k : ℕ}

def batch (k x : ℕ) := ((candidates (max 12 x)).powersetCard k).filter (fun S => S.sup id = x)
def found (k x : ℕ) : Bool :=
  decide (∃ S ∈ batch k x, testAt (elems S) S = true)

theorem batch_spec (S : Finset ℕ) :
    S ∈ batch k x ↔ (S ⊆ pool (max 12 x) ∧ S.card = k) ∧ S.sup id = x := by
  rw [batch,candidates_eq,mem_filter,mem_powersetCard]

theorem found_spec : found k x = true ↔ x ∈ Largest k := by
  rw [found,decide_eq_true_eq]
  constructor
  · rintro ⟨S,h,u⟩
    obtain ⟨⟨hs,hk⟩,ht⟩ := (batch_spec _).mp h
    exact ⟨S,(testAt_spec _ (fun d hd => pool_valid _ d (hs hd))).mp u,hk,ht⟩
  rintro ⟨S,h,c,rfl⟩
  exact ⟨S,(batch_spec _).mpr ⟨⟨(pool_spec h).mpr (le_max_right _ _),c⟩,rfl⟩,
    (testAt_spec _ h.1).mpr h⟩

def scan (k x : ℕ) : ℕ → ℕ
  | 0 => x
  | fuel+1 => if found k x then x else scan k (x+1) fuel

def answer (k : ℕ) := scan k (k+1) (cap k - (k+1))

theorem scan_eq (hk : 5 ≤ k) (fuel : ℕ) (h : x ≤ leastModulus k) (b : leastModulus k ≤ x+fuel) :
    scan k x fuel = leastModulus k := by
  have t := exact_minimum k hk
  induction fuel generalizing x with
  | zero => rw [scan]; omega
  | succ n ih =>
    rw [scan]
    split
    · next hit => exact le_antisymm h (t.2 (found_spec.mp hit))
    next miss =>
    have ne : x ≠ leastModulus k := fun e => miss (found_spec.mpr (e.symm ▸ t.1))
    exact ih (by omega) (by omega)

theorem answer_eq (hk : 5 ≤ k) : answer k = leastModulus k := by
  obtain ⟨S,h,sz,ub⟩ := witness k hk
  have mt := exact_minimum k hk
  have top := (mt.2 (show S.sup id ∈ Largest k from ⟨S,h,sz,rfl⟩)).trans ub
  exact scan_eq hk _ (size_lower mt.1) (by omega)

def tests (k : ℕ) := ∑ x ∈ Icc (k+1) (answer k), (batch k x).card

theorem tests_bound (hk : 11 ≤ k) :
    tests k ≤ (pool (leastModulus k)).card.choose k := by
  have top := size_lower (exact_minimum k (by omega)).1
  rw [tests,answer_eq (by omega)]
  have dis : Set.PairwiseDisjoint (↑(Icc (k+1) (leastModulus k)) : Set ℕ) (batch k) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro S h g
    exact ne (((batch_spec S).mp h).2.symm.trans ((batch_spec S).mp g).2)
  rw [←card_biUnion dis,←card_powersetCard]
  apply card_le_card
  intro S h
  obtain ⟨x,hx,hs⟩ := mem_biUnion.mp h
  obtain ⟨⟨sub,c⟩,_⟩ := (batch_spec _).mp hs
  have u : max 12 x ≤ leastModulus k := max_le (by omega) (mem_Icc.mp hx).2
  apply mem_powersetCard.mpr
  refine ⟨?_,c⟩
  intro a ha
  obtain ⟨g,l,p⟩ := (pool_iff (le_max_left _ _)).mp (sub ha)
  exact (pool_iff (by omega)).mpr ⟨g,l.trans u,fun q h e d => (p q h e d).trans u⟩

theorem subexponential {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (tests k:ℝ) ≤ (1+δ)^k := by
  filter_upwards [eventually_ge_atTop 11,candidates_subexponential hd] with k hk h
  exact (Nat.cast_le.mpr (tests_bound hk)).trans h

#print axioms answer_eq
#print axioms tests_bound
#print axioms subexponential
end E1189.HeightScan
