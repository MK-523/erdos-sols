import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tester and equality arguments for the cross-group construction

All outcomes have equal weight. The estimates below are obtained by
counting finite sets and use only natural numbers. The input inequalities
are the incidence and tester constraints from sections 4 and 5. No
independence hypothesis is needed once the bounds on sums are known.
-/

namespace E1189.Tester
open Finset

variable {P W : Type*} {Ω G : Finset W} {I : Finset P}

/-- A second prime always keeps at least rt positive residual slots.
Pair coverage bounds the first prime by r. A loss in its single-prime
or selector row is represented by the nonnegative quantity missing. -/
theorem test {r rt z zt a x missing : ℕ}
    (pos : 0 < rt) (tester : rt ≤ zt) (capacity : z * zt ≤ r * rt)
    (account : r + a + missing ≤ z + x) :
    z ≤ r ∧ a + missing ≤ x := by
  have h := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left z tester).trans capacity) pos
  omega

/-- All good outcomes must pay at least the target. -/
theorem squeeze {X : W → ℕ} {A : ℕ} (sub : G ⊆ Ω)
    (floorGood : ∀ w ∈ G, A ≤ X w) :
    G.card * A ≤ ∑ w ∈ Ω, X w := by
  calc
    _ = ∑ _w ∈ G, A := by rw [sum_const, nsmul_eq_mul]; simp only [Nat.cast_id]
    _ ≤ ∑ w ∈ G, X w := sum_le_sum floorGood
    _ ≤ _ := sum_le_sum_of_subset sub

/-- If the good outcomes all require A hits, at least one has exactly
A. Otherwise each requires A+1 and the total exceeds its budget. -/
theorem tight {X : W → ℕ} {A : ℕ} (sub : G ⊆ Ω)
    (budget : (∑ w ∈ Ω, X w) ≤ Ω.card * A)
    (rare : (Ω.card - G.card) * (A+1) < Ω.card)
    (floorGood : ∀ w ∈ G, A ≤ X w) :
    ∃ w ∈ G, X w = A := by
  by_contra no
  have h : ∀ w ∈ G, A + 1 ≤ X w := by
    intro w hw
    have h := floorGood w hw
    have ne : X w ≠ A := fun he => no ⟨w,hw,he⟩
    omega
  have bound := (squeeze sub h).trans budget
  rw [Nat.sub_mul, Nat.mul_succ Ω.card] at rare
  omega

/-- A forced increase in the hit requirement cannot occur. -/
theorem no_missing {X : W → ℕ} {A missing : ℕ} (sub : G ⊆ Ω)
    (budget : (∑ w ∈ Ω, X w) ≤ Ω.card * A)
    (rare : (Ω.card - G.card) * (A+1) < Ω.card)
    (need : ∀ w ∈ G, A + missing ≤ X w) :
    missing = 0 := by
  obtain ⟨w,hw,he⟩ := tight sub budget rare (fun w hw => (Nat.le_add_right _ _).trans (need w hw))
  have h := need w hw
  omega

/-- A deficit of 1/d or more in the mean is impossible. Use d = r_q
for an unavailable pqd label and d = r_q+1 for an unavailable qd label. -/
theorem no_deficit {X : W → ℕ} {A d : ℕ} (sub : G ⊆ Ω)
    (floorGood : ∀ w ∈ G, A ≤ X w)
    (rare : (Ω.card - G.card) * A * d < Ω.card) :
    ¬ ((∑ w ∈ Ω, X w) * d + Ω.card ≤ Ω.card * A * d) := by
  have lo := Nat.mul_le_mul_right d (squeeze sub floorGood)
  rw [Nat.sub_mul, Nat.sub_mul] at rare
  omega

/-- The number of good outcomes with a strict excess. -/
theorem excess {X : W → ℕ} {A : ℕ} (sub : G ⊆ Ω)
    (budget : (∑ w ∈ Ω, X w) ≤ Ω.card * A)
    (floorGood : ∀ w ∈ G, A ≤ X w) :
    (G.filter fun w => A < X w).card ≤ (Ω.card - G.card) * A := by
  have h : (∑ w ∈ G, (A + if A < X w then 1 else 0)) ≤ Ω.card * A := by
    apply le_trans _ ((sum_le_sum_of_subset (f:=X) sub).trans budget)
    refine sum_le_sum fun w hw => ?_
    have := floorGood w hw
    split <;> omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole] at h
  simp only [Nat.cast_id] at h
  rw [Nat.sub_mul]
  omega

/-- The same good outcome realizes all targets exactly. This follows
by applying the one-dimensional lemma to the sum over all primes. -/
theorem simultaneous {X : P → W → ℕ} {A : P → ℕ} (sub : G ⊆ Ω)
    (budget : ∀ p ∈ I, (∑ w ∈ Ω, X p w) ≤ Ω.card * A p)
    (floorGood : ∀ p ∈ I, ∀ w ∈ G, A p ≤ X p w)
    (rare : (Ω.card - G.card) * (1 + ∑ p ∈ I, A p) < Ω.card) :
    ∃ w ∈ G, ∀ p ∈ I, X p w = A p := by
  have joint : (∑ w ∈ Ω, ∑ p ∈ I, X p w) ≤ Ω.card * (∑ p ∈ I, A p) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum budget
  rw [Nat.add_comm 1] at rare
  obtain ⟨w,hw,he⟩ := tight sub joint rare
    (fun w hw => sum_le_sum fun p hp => floorGood p hp w hw)
  refine ⟨w,hw,fun p hp => ?_⟩
  by_contra ne
  have lt : A p < X p w := lt_of_le_of_ne (floorGood p hp w hw) (Ne.symm ne)
  exact (ne_of_gt (sum_lt_sum (fun q hq => floorGood q hq w hw) ⟨p,hp,lt⟩)) he

/-- If X=A then every residual domain has at least R values. Any pair
forced to cover the Cartesian product must use all its slots. -/
theorem pairs {P : Type*} {I : Finset P} {X A R Z : P → ℕ}
    {pins : P → P → ℕ} (cross : P → P → Prop)
    (he : ∀ p ∈ I, X p = A p)
    (bound : ∀ p ∈ I, R p + A p ≤ Z p + X p)
    (limits : ∀ p ∈ I, ∀ q ∈ I, cross p q →
      Z p * Z q ≤ pins p q ∧ pins p q ≤ R p * R q) :
    ∀ p ∈ I, ∀ q ∈ I, cross p q → pins p q = R p * R q := by
  have lo (p : P) (hp : p ∈ I) : R p ≤ Z p := by
    have := bound p hp
    rw [he p hp] at this
    omega
  intro p hp q hq h
  obtain ⟨l,r⟩ := limits p hp q hq h
  exact Nat.le_antisymm r ((Nat.mul_le_mul (lo p hp) (lo q hq)).trans l)

/-- Joint consequence of the tester, total budget, and pair incidence
hypotheses. Here missing p counts unavailable single/selector labels.
The second conclusion rules out a drop of 1/d in the mean whenever
the indicated scaled exceptional-set inequality holds. -/
theorem rigidity {X Z : P → W → ℕ} {A R missing : P → ℕ}
    {pins : P → P → ℕ} (cross : P → P → Prop) (sub : G ⊆ Ω)
    (budget : ∀ p ∈ I, (∑ w ∈ Ω, X p w) ≤ Ω.card * A p)
    (account : ∀ p ∈ I, ∀ w ∈ G, R p + A p + missing p ≤ Z p w + X p w)
    (tested : ∀ p ∈ I, ∀ w ∈ G, ∃ rt zt : ℕ,
      0 < rt ∧ rt ≤ zt ∧ Z p w * zt ≤ R p * rt)
    (limits : ∀ w ∈ G, ∀ p ∈ I, ∀ q ∈ I, cross p q →
      Z p w * Z q w ≤ pins p q ∧ pins p q ≤ R p * R q)
    (rare : (Ω.card - G.card) * (1 + ∑ p ∈ I, A p) < Ω.card) :
    (∀ p ∈ I, missing p = 0) ∧
    (∀ p ∈ I, ∀ d : ℕ, (Ω.card - G.card) * A p * d < Ω.card →
      Ω.card * A p * d < (∑ w ∈ Ω, X p w) * d + Ω.card) ∧
    (∃ w ∈ G, ∀ p ∈ I, X p w = A p) ∧
    (∀ p ∈ I, ∀ q ∈ I, cross p q → pins p q = R p * R q) := by
  have need (p : P) (hp : p ∈ I) (w : W) (hw : w ∈ G) :
      A p + missing p ≤ X p w := by
    obtain ⟨_,_,ht,hz,hc⟩ := tested p hp w hw
    exact (test ht hz hc (account p hp w hw)).2
  have floorGood (p : P) (hp : p ∈ I) (w : W) (hw : w ∈ G) :
      A p ≤ X p w := (Nat.le_add_right _ _).trans (need p hp w hw)
  obtain ⟨w,hw,he⟩ := simultaneous sub budget floorGood rare
  refine ⟨?_, ?_, ⟨w,hw,he⟩, ?_⟩
  · intro p hp
    have h := need p hp w hw
    rw [he p hp] at h
    omega
  · intro p hp d err
    exact Nat.lt_of_not_ge (no_deficit sub (floorGood p hp) err)
  · exact pairs (Z := fun p => Z p w) cross he
      (fun p hp => (Nat.le_add_right _ _).trans (account p hp w hw)) (limits w hw)

#print axioms test
#print axioms tight
#print axioms no_missing
#print axioms no_deficit
#print axioms excess
#print axioms simultaneous
#print axioms pairs
#print axioms rigidity
end E1189.Tester

