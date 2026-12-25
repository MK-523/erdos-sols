import Selector
import Tester
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Product-space concentration for the medium coordinates

All estimates are finite counts. Resampling one coordinate is implemented
by a bijection that swaps it with an extra independent value. This gives
the frequency and shifted moment inequalities without postulating a grid
decomposition or probabilistic independence.
-/

namespace E1189.Random
open Finset Function
variable {P Q : Type} [DecidableEq Q] [Fintype Q] {W : Q → Type} [∀ q, Fintype (W q)]

set_option maxHeartbeats 1500000

def X (hit : P → ∀ q, W q → ℕ) (p : P) (w : ∀ q, W q) : ℕ :=
  ∑ q, hit p q (w q)

def A (t : P → Q → ℕ) (p : P) : ℕ := ∑ q, t p q

abbrev outcomes (W : Q → Type) [∀ q, Fintype (W q)] : Finset (∀ q, W q) := univ

def resample (W : Q → Type) (q : Q) :
    ((∀ i, W i) × W q) ≃ ((∀ i, W i) × W q) where
  toFun z := (update z.1 q z.2, z.1 q)
  invFun z := (update z.1 q z.2, z.1 q)
  left_inv := by rintro ⟨g,v⟩; simp only [update_idem, update_eq_self, update_self]
  right_inv := by rintro ⟨g,v⟩; simp only [update_idem, update_eq_self, update_self]

theorem exchange (q : Q) (f : (∀ q, W q) → ℕ) :
    (∑ w, f w) * Fintype.card (W q) = ∑ w, ∑ u : W q, f (update w q u) := by
  let g := fun z : (∀ i, W i) × W q => f z.1
  have e := (resample W q).sum_comp g
  rw [← univ_product_univ, sum_product, sum_product] at e
  change (∑ w, ∑ u : W q, f (update w q u)) = (∑ w, ∑ _u : W q, f w) at e
  rw [e,sum_mul]
  apply sum_congr rfl
  intro w _
  simp [Nat.mul_comm]

theorem frequency (q : Q) (f : W q → ℕ) :
    (∑ w : ∀ q, W q, f (w q)) * Fintype.card (W q) =
      (outcomes W).card * ∑ u, f u := by
  rw [exchange (W:=W) q (fun w => f (w q))]
  simp [outcomes]

variable (hit : P → ∀ q, W q → ℕ) (t : P → Q → ℕ) (p : P)

omit [∀ q, Fintype (W q)] in
theorem update_le (q : Q) (w : ∀ j, W j) (v : W q) {B : ℕ}
    (hv : hit p q v ≤ B) : X hit p (update w q v) ≤ X hit p w + B := by
  unfold X
  rw [← sum_erase_add univ (fun j => hit p j (update w q v j)) (mem_univ q),
      ← sum_erase_add univ (fun j => hit p j (w j)) (mem_univ q), update_self]
  refine Nat.add_le_add ?_ hv
  refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

theorem shift [∀ q, Nonempty (W q)] (q : Q) {B : ℕ}
    (cap : (∑ v, hit p q v) ≤ Fintype.card (W q) * t p q)
    (bounded : ∀ v, hit p q v ≤ B) (s d : ℕ) :
    (∑ w, (X hit p w + s)^d * hit p q (w q)) ≤
      (∑ w, (X hit p w + (s+B))^d) * t p q := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:= W q))
  rw [exchange (W:=W) q (fun w => (X hit p w + s)^d * hit p q (w q)),sum_mul,sum_mul]
  apply sum_le_sum
  intro w _
  calc
    _ ≤ ∑ v, (X hit p w + (s+B))^d * hit p q v := by
      apply sum_le_sum
      intro v _
      rw [update_self]
      have e := update_le hit p q w v (bounded v)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (X hit p w + (s+B))^d * (Fintype.card (W q) * t p q) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ cap
    _ = _ := by ac_rfl

/-- A d-th moment estimate obtained by resampling one coordinate in
each summand of the final factor. -/
theorem moment [∀ q, Nonempty (W q)] {B : ℕ}
    (cap : ∀ q, (∑ v, hit p q v) ≤ Fintype.card (W q) * t p q)
    (bounded : ∀ q v, hit p q v ≤ B) (s d : ℕ) :
    (∑ w, (X hit p w + s)^d) ≤ (outcomes W).card * (A t p + s + d*B)^d := by
  induction d generalizing s with
  | zero => simp [outcomes]
  | succ d ih =>
    let f := fun w => (X hit p w + s)^d
    let V := ∑ w, (X hit p w + (s+B))^d
    have parts : (∑ w, f w * X hit p w) ≤ V * A t p := by
      simp only [X, A, mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro q _
      exact shift hit t p q (cap q) (bounded q) s d
    have extra : (∑ w, f w) ≤ V := by
      apply sum_le_sum
      intro w _
      exact Nat.pow_le_pow_left (by omega) _
    have step : (∑ w, (X hit p w + s)^d.succ) ≤ V * (A t p + s) := by
      simp only [Nat.pow_succ, Nat.mul_add, sum_add_distrib, ← sum_mul]
      exact Nat.add_le_add parts (Nat.mul_le_mul_right _ extra)
    have prior : V ≤ (outcomes W).card * (A t p + s + d.succ*B)^d := by
      rw [show A t p + s + d.succ*B = A t p + (s+B) + d*B by
        rw [Nat.succ_mul]; omega]
      exact ih (s+B)
    refine step.trans ?_
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul prior (by omega)

variable [Fintype P]

/-- The total number of outcomes is positive whenever every medium
coordinate has at least one value. -/
theorem positive [∀ q, Nonempty (W q)] :
    0 < (outcomes W).card := by
  classical
  exact card_pos.mpr ⟨fun q => Classical.choice (inferInstance : Nonempty (W q)), mem_univ _⟩

noncomputable def good (hit : P → ∀ q, W q → ℕ) (h : P → ℕ) :
    Finset (∀ q, W q) := by
  classical
  exact (outcomes W).filter fun w => ∀ p, 100 * X hit p w < h p

theorem mem_good (h : P → ℕ) (w : ∀ q, W q) :
    w ∈ good hit h ↔ ∀ p, 100 * X hit p w < h p := by
  classical
  simp [good,outcomes]

/-- Parameters for Section 4, stated using only integer counts.
The available labels in the block (p,q) are recorded by pairs.
The degree d is free. The two scale inequalities are the only
numerical requirements for concentration. -/
structure Valid (hit : P → ∀ q, W q → ℕ) (t : P → Q → ℕ) (h : P → ℕ)
    (r : Q → ℕ) (pairs : P → Q → ℕ) (B : P → ℕ) (d m : ℕ) : Prop where
  rpos : ∀ q, 0 < r q
  lo : ∀ q, r q ≤ Fintype.card (W q)
  hi : ∀ q, Fintype.card (W q) ≤ m
  available : ∀ p q, pairs p q ≤ r q * t p q
  hits : ∀ p q, (∑ v, hit p q v) ≤ pairs p q
  width : ∀ p q, pairs p q ≤ B p
  mp : 0 < m
  dp : 0 < d
  bp : ∀ p, 0 < B p
  scale : ∀ p, 200 * (A t p + d * B p) ≤ h p
  degree : Fintype.card P * (1 + ∑ p, A t p) * m < 2^d

namespace Valid
variable {hit : P → ∀ q, W q → ℕ} {t : P → Q → ℕ} {h : P → ℕ}
    {r : Q → ℕ} {pairs : P → Q → ℕ} {B : P → ℕ} {d m : ℕ}
    (v : Valid hit t h r pairs B d m)

include v

omit [DecidableEq Q] in
theorem nonempty (q : Q) : Nonempty (W q) :=
  Fintype.card_pos_iff.mp ((v.rpos q).trans_le (v.lo q))

omit [DecidableEq Q] in
theorem bound (p : P) (q : Q) (u : W q) : hit p q u ≤ B p :=
  (single_le_sum (f:=hit p q) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans
    ((v.hits p q).trans (v.width p q))

omit [DecidableEq Q] in
theorem cap (p : P) (q : Q) :
    (∑ u, hit p q u) ≤ Fintype.card (W q) * t p q :=
  (v.hits p q).trans ((v.available p q).trans (Nat.mul_le_mul_right _ (v.lo q)))

omit [DecidableEq Q] in
theorem zero (p : P) (ht : ∀ q, t p q = 0) (w : ∀ q, W q) :
    X hit p w = 0 := by
  apply sum_eq_zero
  intro q _
  have le := (single_le_sum (f:=hit p q) (fun _ _ => Nat.zero_le _) (mem_univ (w q))).trans
    (v.cap p q)
  simpa [ht] using le

theorem freq (p : P) (q : Q) :
    (∑ w : ∀ i, W i, hit p q (w q)) * Fintype.card (W q) ≤
      (outcomes W).card * pairs p q := by
  rw [frequency q (hit p q)]
  exact Nat.mul_le_mul_left _ (v.hits p q)

theorem budget_one (p : P) (q : Q) :
    (∑ w : ∀ i, W i, hit p q (w q)) ≤ (outcomes W).card * t p q := by
  apply Nat.le_of_mul_le_mul_right _ ((v.rpos q).trans_le (v.lo q))
  rw [frequency q (hit p q), Nat.mul_assoc, Nat.mul_comm (t p q)]
  exact Nat.mul_le_mul_left _ (v.cap p q)

theorem budget (p : P) :
    (∑ w ∈ outcomes W, X hit p w) ≤ (outcomes W).card * A t p := by
  unfold X A
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun q _ => v.budget_one p q

omit v in
theorem sub : good hit h ⊆ outcomes W := subset_univ _

omit v in
theorem light (p : P) (w : ∀ q, W q) (hw : w ∈ good hit h) :
    100 * X hit p w < h p := (mem_good hit h w).mp hw p

/-- Integer Markov bound, with one failure costing 2^d. -/
theorem tail (p : P) :
    (∑ w, Selector.tail (h p) d (X hit p w)) ≤ (outcomes W).card := by
  let : ∀ q, Nonempty (W q) := v.nonempty
  let L := A t p + d * B p
  have Lpos : 0 < L := Nat.add_pos_right _ (Nat.mul_pos v.dp (v.bp p))
  have gap : 200 * L ≤ h p := v.scale p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=d) Lpos)
  have bd : (∑ w, X hit p w ^ d) ≤ (outcomes W).card * L^d := by
    simpa only [Nat.add_zero,L] using moment hit t p (v.cap p) (v.bound p) 0 d
  refine le_trans ?_ bd
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  unfold Selector.tail
  split
  · rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  · simp

/-- Union bound over the large primes. -/
theorem union :
    ((outcomes W).card - (good hit h).card) * 2^d ≤
      Fintype.card P * (outcomes W).card := by
  classical
  let bad := outcomes W \ good hit h
  let f := fun w p => Selector.tail (h p) d (X hit p w)
  have bd : ∀ w ∈ bad, 2^d ≤ ∑ p, f w p := by
    intro w hw
    have no := (mem_sdiff.mp hw).2
    rw [mem_good] at no
    obtain ⟨p,hp⟩ := not_forall.mp no
    have ge := Nat.le_of_not_gt hp
    have a := single_le_sum (f:=f w) (fun _ _ => Nat.zero_le _) (mem_univ p)
    exact le_trans (by simp [f,Selector.tail,ge]) a
  have size : bad.card = (outcomes W).card - (good hit h).card :=
    card_sdiff_of_subset (subset_univ _)
  rw [← size]
  calc
    _ = ∑ _w ∈ bad, 2^d := by simp
    _ ≤ ∑ w ∈ bad, ∑ p, f w p := sum_le_sum bd
    _ ≤ ∑ w ∈ outcomes W, ∑ p, f w p := sum_le_sum_of_subset (sdiff_subset)
    _ = ∑ p, ∑ w ∈ outcomes W, f w p := by rw [sum_comm]
    _ ≤ ∑ _p : P, (outcomes W).card := sum_le_sum fun p _ => v.tail p
    _ = _ := by simp

theorem rare_scaled :
    ((outcomes W).card - (good hit h).card) * (1 + ∑ p, A t p) * m <
      (outcomes W).card := by
  let : ∀ q, Nonempty (W q) := v.nonempty
  have npos : 0 < (outcomes W).card := positive
  have degree := v.degree
  rw [Nat.add_comm 1] at degree ⊢
  exact Selector.small_exception npos v.union degree

theorem rare :
    ((outcomes W).card - (good hit h).card) * (1 + ∑ p, A t p) <
      (outcomes W).card := by
  have aux := Nat.mul_le_mul_left
    (((outcomes W).card - (good hit h).card) * (1 + ∑ p, A t p)) v.mp
  rw [Nat.mul_one] at aux
  exact aux.trans_lt v.rare_scaled

theorem rare_one (p : P) :
    ((outcomes W).card - (good hit h).card) * A t p * m <
      (outcomes W).card := by
  have a : A t p ≤ 1 + ∑ p, A t p :=
    (single_le_sum (f:=A t) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans
      (Nat.le_add_left _ _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)).trans_lt v.rare_scaled

/-- Losing a class in a medium-pair row or an additional unused
medium value creates a deficit in the aggregate expectation. -/
theorem deficit (p : P) (q : Q) (ht : 0 < t p q)
    (bad : ¬ (Fintype.card (W q) = r q ∧ pairs p q = r q * t p q)) :
    (∑ w ∈ outcomes W, X hit p w) * m + (outcomes W).card ≤
      (outcomes W).card * A t p * m := by
  let n := (outcomes W).card
  let f := fun j => (∑ w : ∀ i, W i, hit p j (w j)) * m
  let g := fun j => n * t p j * m
  have part : f q + n ≤ g q :=
    (Selector.pair_account (v.rpos q) ht (v.lo q) (v.hi q)
      (v.available p q) (v.freq p q)).2.resolve_right bad
  have aux : (∑ j, f j) + n ≤ ∑ j, g j := by
    rw [← sum_erase_add univ f (mem_univ q), ← sum_erase_add univ g (mem_univ q),
      Nat.add_assoc]
    exact Nat.add_le_add (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (v.budget_one p j)) part
  unfold X A
  rw [sum_comm,mul_sum,sum_mul,sum_mul]
  exact aux

/-- The scaled no-deficit output of the tester argument suffices to
force full availability for all pairs, including those with t=0, and
all single medium rows. -/
theorem all (some : ∀ q, ∃ p, 0 < t p q)
    (noDeficit : ∀ p, ∀ e : ℕ,
      ((outcomes W).card - (good hit h).card) * A t p * e < (outcomes W).card →
      (outcomes W).card * A t p * e < (∑ w ∈ outcomes W, X hit p w) * e + (outcomes W).card) :
    (∀ q, Fintype.card (W q) = r q) ∧ (∀ p q, pairs p q = r q * t p q) := by
  have both (p : P) (q : Q) (ht : 0 < t p q) :
      Fintype.card (W q) = r q ∧ pairs p q = r q * t p q := by
    by_contra bad
    exact (not_lt_of_ge (v.deficit p q ht bad)) (noDeficit p m (v.rare_one p))
  constructor
  · intro q
    obtain ⟨p,hp⟩ := some q
    exact (both p q hp).1
  · intro p q
    by_cases ht : 0 < t p q
    · exact (both p q ht).2
    · have tz : t p q = 0 := by omega
      apply Nat.le_antisymm (v.available p q)
      simp [tz]

#print axioms moment
#print axioms budget
#print axioms rare_scaled
#print axioms all

end Valid
end E1189.Random

