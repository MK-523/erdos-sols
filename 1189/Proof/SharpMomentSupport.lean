import Random
import Certificate
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Bounding a weighted family by its arity and support multiplicity

Each label specifies one medium-prime support.  In the construction no support
carries more than the largest number of multipliers in any row.  We charge
each nonempty support to all its elements, then apply induction after erasing
one element.  This also handles the empty support without a case on its size.
-/
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}

def Multiplicity (labels : Finset L) (supp : L → Finset Q) (N : ℕ) : Prop :=
  ∀ S, (labels.filter fun i => supp i = S).card ≤ N

theorem sum_products (a : Q → ℚ) (ha : ∀ q, 0 ≤ a q)
    (labels : Finset L) (supp : L → Finset Q)
    (hm : Multiplicity labels supp N)
    (hw : ∀ i ∈ labels, (supp i).card ≤ D) :
    (∑ i ∈ labels, ∏ q ∈ supp i, a q) ≤ N * (1 + ∑ q, a q)^D := by
  induction D generalizing labels supp with
  | zero =>
    have e (i : L) (hi : i ∈ labels) : supp i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw i hi))
    have sn : labels.card ≤ N := (card_le_card (show labels ⊆ labels.filter (fun i => supp i = ∅)
      from fun i hi => mem_filter.mpr ⟨hi,e i hi⟩)).trans (hm ∅)
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)) (fun i hi => by rw [e i hi,prod_empty])]
    simpa using (Nat.cast_le (α:=ℚ)).mpr sn
  | succ d ih =>
    let F (i : L) (q : Q) := if q ∈ supp i then a q * ∏ j ∈ (supp i).erase q, a j else (0:ℚ)
    have charge (i : L) : (∏ q ∈ supp i, a q) ≤ (if supp i = ∅ then (1:ℚ) else 0) + ∑ q, F i q := by
      have pos (q : Q) (_ : q ∈ univ) : 0 ≤ F i q := by
        unfold F
        split
        · exact mul_nonneg (ha q) (prod_nonneg fun j _ => ha j)
        · exact le_rfl
      by_cases h : supp i = ∅
      · rw [h,prod_empty,if_pos rfl]
        exact le_add_of_nonneg_right (sum_nonneg pos)
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr h
      rw [if_neg h,zero_add]
      have part := single_le_sum pos (mem_univ q)
      simpa only [F,if_pos hq,mul_prod_erase _ a hq] using part
    have each (q : Q) : (∑ i ∈ labels, F i q) ≤ a q * (N * (1 + ∑ j, a j)^d) := by
      let ls := labels.filter fun i => q ∈ supp i
      let s := fun i => (supp i).erase q
      have mm : Multiplicity ls s N := by
        intro S
        apply le_trans _ (hm (insert q S))
        apply card_le_card
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        obtain ⟨mem,hq⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem, by rw [← he]; exact (insert_erase hq).symm⟩
      have sw (i : L) (hi : i ∈ ls) : (s i).card ≤ d := by
        obtain ⟨mem,hq⟩ := mem_filter.mp hi
        unfold s
        rw [card_erase_of_mem hq]
        have := hw i mem
        omega
      simp only [F,← sum_filter,← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih ls s mm sw) (ha q)
    have one : (1:ℚ) ≤ (1 + ∑ q, a q)^d :=
      one_le_pow₀ (le_add_of_nonneg_right (sum_nonneg fun q _ => ha q))
    calc
      _ ≤ ∑ i ∈ labels, ((if supp i = ∅ then (1:ℚ) else 0) + ∑ q, F i q) :=
        sum_le_sum fun i _ => charge i
      _ ≤ N * (1 + ∑ q, a q)^d + ∑ q, a q * (N * (1 + ∑ j, a j)^d) := by
        rw [sum_add_distrib,sum_boole,sum_comm (s:=labels)]
        refine add_le_add ?_ (sum_le_sum fun q _ => each q)
        exact ((Nat.cast_le (α:=ℚ)).mpr (hm ∅)).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
      _ = _ := by rw [← sum_mul,pow_succ];ring

#print axioms sum_products
end E1189.SharpMoment
