import DigitsSupply
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
/-!
# Finite divisor supply

The permitted base consists of primes p from ns with powers p^(e p).
For any other prime p, the forbidden factor is p itself. For a permitted
prime it is p^(e p + 1). Counting all multiples gives a lower bound
requiring no asymptotic hypothesis or independence of divisibilities.
-/
namespace E1189.Chain.Digits
open Finset

variable (e : ℕ → ℕ) (ns : List ℕ)

def forbidden (p : ℕ) : ℕ :=
  if p ∈ ns then p^(e p+1) else p

def bad (z : ℕ) : Finset ℕ :=
  (((range (z+1)).filter Nat.Prime).image (forbidden e ns)).filter (· ≤ z)

/-- The positive divisors of the base period at most z. -/
def available (z : ℕ) : Finset ℕ :=
  ((range (z+1)).erase 0).filter fun u => u ∣ D e ns

variable {e ns} {z x p : ℕ}

theorem mem_available :
    x ∈ available e ns z ↔ 0 < x ∧ x ≤ z ∧ x ∣ D e ns := by
  simp only [available,mem_filter,mem_erase,mem_range]
  omega

theorem bad_pos {b : ℕ} (hb : b ∈ bad e ns z) : 0 < b := by
  obtain ⟨h,_⟩ := mem_filter.mp hb
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have pos := (mem_filter.mp hq).2.pos
  unfold forbidden
  split
  · exact Nat.pow_pos pos
  · exact pos

theorem forbidden_ge (e : ℕ → ℕ) (ns : List ℕ) (_hp : Nat.Prime p) : p ≤ forbidden e ns p := by
  unfold forbidden
  split
  · exact Nat.le_self_pow (by omega) _
  · exact le_rfl

/-- If a positive number misses every forbidden factor it divides
the period. This uses one prime power at a time. -/
theorem avoids_dvd (hx : 0 < x) (hsmall : x ≤ z)
    (h : ∀ b ∈ bad e ns z, ¬ b ∣ x) : x ∣ D e ns := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  have no : ¬ forbidden e ns p ∣ x := by
    intro hf
    have bound := (Nat.le_of_dvd hx hf).trans hsmall
    have small := (forbidden_ge e ns hp).trans bound
    exact h _ (mem_filter.mpr ⟨mem_image.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small),hp⟩,rfl⟩,bound⟩) hf
  by_cases hmem : p ∈ ns
  · rw [forbidden,if_pos hmem] at no
    have hk : k ≤ e p := by
      by_contra! gt
      exact no (dvd_trans (Nat.pow_dvd_pow _ gt) hpk)
    exact dvd_trans (Nat.pow_dvd_pow _ hk) (top_dvd e hmem)
  · rw [forbidden,if_neg hmem] at no
    cases k with
    | zero => simp
    | succ k =>
      have dv : p ∣ p^(k+1) := by rw [Nat.pow_succ]; exact dvd_mul_left _ _
      exact (no (dvd_trans dv hpk)).elim

theorem multiple_mem (hx : 0 < x) (le : x ≤ z) (dv : p ∣ x) :
    x ∈ multiplesTo z p := by
  have eq := Nat.div_mul_cancel dv
  have pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx dv) (Nat.pos_of_dvd_of_pos dv hx)
  have bound : x / p ≤ z / p := Nat.div_le_div_right le
  exact mem_image.mpr ⟨x / p - 1,mem_range.mpr (by omega),by
    rw [Nat.sub_add_cancel pos,eq]⟩

theorem cover_range (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    (range (z+1)).erase 0 ⊆ available e ns z ∪ (bad e ns z).biUnion (multiplesTo z) := by
  intro x hx
  obtain ⟨nz,lt⟩ := mem_erase.mp hx
  have pos : 0 < x := Nat.pos_of_ne_zero nz
  have le : x ≤ z := Nat.le_of_lt_succ (mem_range.mp lt)
  apply mem_union.mpr
  by_cases h : ∀ b ∈ bad e ns z, ¬ b ∣ x
  · exact Or.inl (mem_available.mpr ⟨pos,le,avoids_dvd pos le h⟩)
  · push Not at h
    obtain ⟨p,hp,dv⟩ := h
    exact Or.inr (mem_biUnion.mpr ⟨p,hp,multiple_mem pos le dv⟩)

/-- The integer union bound, retaining all floors. -/
theorem supply_floor (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    z ≤ (available e ns z).card + ∑ b ∈ bad e ns z, z / b := by
  have h := (card_le_card (cover_range e ns z)).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < z+1)),card_range,Nat.add_sub_cancel] at h
  apply h.trans
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
  apply sum_le_sum
  intro b _
  exact card_image_le.trans (card_range _).le

def density (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) : ℚ :=
  1 - reciprocal (bad e ns z)

/-- The rational lower bound z(1 - sum_b 1/b) for D(z). -/
theorem supply_bound (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    (z:ℚ) * density e ns z ≤ ((available e ns z).card : ℚ) := by
  have h := Nat.cast_le (α:=ℚ) |>.mpr (supply_floor e ns z)
  rw [Nat.cast_add,Nat.cast_sum] at h
  have sm : (∑ b ∈ bad e ns z, ((z/b:ℕ):ℚ)) ≤ (z:ℚ) * reciprocal (bad e ns z) := by
    rw [reciprocal,mul_sum]
    apply sum_le_sum
    intro b hb
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr (bad_pos hb)),← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
  rw [density,mul_sub,mul_one]
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl sm))

theorem candidate_eq (e : ℕ → ℕ) (ns : List ℕ) (n : ℕ) :
    candidates e ns n = available e (ns.filter (· < n)) (2*n) := rfl

theorem prefix_eq (e : ℕ → ℕ) (ns : List ℕ) {n : ℕ} (hn : 0 < n) :
    prefixSet e ns n = available e (ns.filter (· < n)) (n-1) := by
  unfold available prefixSet
  rw [Nat.sub_add_cancel hn]

theorem candidates_enough {n : ℕ}
    (h : reciprocal (bad e (ns.filter (· < n)) (2*n)) ≤ 1/2) :
    n-1 ≤ (candidates e ns n).card := by
  apply (Nat.sub_le n 1).trans
  rw [candidate_eq]
  apply Nat.cast_le (α:=ℚ) |>.mp
  apply le_trans _ (supply_bound _ _ _)
  rw [density,Nat.cast_mul,Nat.cast_ofNat]
  have hd : (1:ℚ)/2 ≤ 1 - reciprocal (bad e (ns.filter (· < n)) (2*n)) := by linarith
  calc
    _ = 2*(n:ℚ) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (mul_nonneg (by decide) (Nat.cast_nonneg _))

/-- The exact integer version can be helpful even when the simple
one-half test fails for a few small radices. -/
theorem candidates_enough_floor {n : ℕ}
    (h : (∑ b ∈ bad e (ns.filter (· < n)) (2*n), (2*n) / b) ≤ n + 1) :
    n-1 ≤ (candidates e ns n).card := by
  rw [candidate_eq]
  have bound := supply_floor e (ns.filter (· < n)) (2*n)
  omega

def omitted (ns : List ℕ) (z : ℕ) :=
  (range (z+1)).filter fun p => p.Prime ∧ p ∉ ns

def excessive (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :=
  (ns.toFinset.image fun p => p^(e p+1)).filter (· ≤ z)

theorem bad_subset (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    bad e ns z ⊆ omitted ns z ∪ excessive e ns z := by
  intro b hb
  obtain ⟨hb,le⟩ := mem_filter.mp hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  apply mem_union.mpr
  by_cases hn : p ∈ ns
  · rw [forbidden,if_pos hn] at le ⊢
    exact Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨p,List.mem_toFinset.mpr hn,rfl⟩,le⟩)
  · rw [forbidden,if_neg hn]
    exact Or.inl (mem_filter.mpr ⟨h,pr,hn⟩)

theorem bad_reciprocal (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    reciprocal (bad e ns z) ≤ reciprocal (omitted ns z) + reciprocal (excessive e ns z) := by
  have le : reciprocal (bad e ns z) ≤ reciprocal (omitted ns z ∪ excessive e ns z) :=
    sum_le_sum_of_subset_of_nonneg (bad_subset e ns z)
      (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  have nd := nonnegative (omitted ns z ∩ excessive e ns z)
  apply le.trans
  unfold reciprocal at nd ⊢
  exact (le_add_of_nonneg_right nd).trans (le_of_eq sum_union_inter)

theorem split_bound (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    (z:ℚ) * (1 - (reciprocal (omitted ns z) + reciprocal (excessive e ns z))) ≤
      ((available e ns z).card : ℚ) :=
  (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (bad_reciprocal e ns z) 1) (Nat.cast_nonneg _)).trans (supply_bound e ns z)

/-- With exponents given by the base cutoff Y, every excessive power
is strictly larger than Y. -/
theorem excessive_large {Y : ℕ} (prime : ∀ p ∈ ns, Nat.Prime p)
    (hx : x ∈ excessive (fun p => Nat.log p Y) ns z) : Y < x ∧ x ≤ z := by
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  exact ⟨Nat.lt_pow_succ_log_self (prime q (List.mem_toFinset.mp hq)).one_lt _,hz⟩

#print axioms avoids_dvd
#print axioms supply_floor
#print axioms supply_bound
#print axioms candidates_enough
#print axioms split_bound
#print axioms excessive_large

end E1189.Chain.Digits

