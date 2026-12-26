import Spare
import Spread1189
import Symmetric1189

/-!
# A global sum with no individual covering tests

The two modes use the number of assignments with one spare symbol
and the increase in this number on adding a second spare symbol.
Every weight depends on a single modulus and a subset of the same
interval. All operations in the formula are independent of the answer.
-/
noncomputable section
namespace E1189.Moments
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Term := Bool × Finset ℕ

def terms (X : Finset ℕ) : Finset Term :=
  ({true,false} : Finset Bool) ×ˢ X.powerset

def factor (a : Term) (d : ℕ) : ℚ :=
  (d:ℚ) + ((if a.1 then 2 else 1 : ℕ) : ℚ) - holes a.2 d

def sign (gap : Bool) (a : Term) : ℚ :=
  if gap then
    if a.1 then (-1:ℚ)^a.2.card else -((-1:ℚ)^a.2.card)
  else if a.1 then 0 else (-1:ℚ)^a.2.card

lemma ordinary (S X : Finset ℕ) :
    capacity (terms X) (sign false) factor S = z S X 1 := by
  rw [capacity,terms,sum_product,sum_insert (by simp),sum_singleton]
  simp [sign,factor,z]

lemma difference (S X : Finset ℕ) :
    capacity (terms X) (sign true) factor S = z S X 2 - z S X 1 := by
  rw [capacity,terms,sum_product,sum_insert (by simp),sum_singleton]
  simp only [factor,sign, Bool.false_eq_true, if_false, if_true, neg_mul, sum_neg_distrib,
    z, sub_eq_add_neg]

def degree (k : ℕ) := (2^k+2)^k

/-- This branch of the arithmetic formula is the sum of the zero indicator
over the pool, applied to the corresponding assignment count. -/
def branch (V : Finset ℕ) (k : ℕ) (gap : Bool) : ℚ :=
  spread (terms (range (2^k))) (sign gap) factor
    (fun w => elem V w k) (degree k) (fun _ => 1)

def expression (V : Finset ℕ) (k : ℕ) : ℚ :=
  branch V k true - branch V k false

lemma branch_eq (V : Finset ℕ) (k : ℕ) (gap : Bool) :
    branch V k gap = ∑ S ∈ V.powersetCard k,
      zeroPoly (degree k) (capacity (terms (range (2^k))) (sign gap) factor S) := by
  unfold branch
  rw [spread_eq _ _ _ _ V k (fun w => elem_eq V w k)]
  simp

lemma indicator {S : Finset ℕ} {k : ℕ} (hv : Valid S) (hk : S.card = k)
    (hb : ∀ d ∈ S, d ≤ 2^k) :
    zeroPoly (degree k) (z S (range (2^k)) 2 - z S (range (2^k)) 1) -
      zeroPoly (degree k) (z S (range (2^k)) 1) = if Irred S then 1 else 0 := by
  let X := range (2^k)
  let a := (good S X 1).card
  let b := (good S X 2).card
  have ha : a ≤ degree k := good_le hk hb (by decide)
  have hb' : b ≤ degree k := good_le hk hb (by decide)
  have le : a ≤ b := card_le_card (spare_le S X)
  have hit : 0 < a ↔ Covers S := good_pos hv hk
  have part : a < b ↔ ∃ U ⊂ S, Covers U := spare_lt hv hk
  rw [z_eq hv,z_eq hv]
  change zeroPoly (degree k) ((b:ℚ) - (a:ℚ)) - zeroPoly (degree k) (a:ℚ) = _
  rw [← Nat.cast_sub le]
  by_cases irr : Irred S
  · have eq : b - a = 0 := by
      apply Nat.sub_eq_zero_of_le
      by_contra! gt
      obtain ⟨U,hu,cov⟩ := part.mp gt
      exact irr.2.2 U hu cov
    rw [if_pos irr,eq,Nat.cast_zero,zeroPoly_zero,zeroPoly_pos (hit.mpr irr.2.1) ha,sub_zero]
  rw [if_neg irr]
  by_cases h : 0 < a
  · have lt : a < b := by
      by_contra ne
      exact irr ⟨hv,hit.mp h,fun U hu cov => ne (part.mpr ⟨U,hu,cov⟩)⟩
    rw [zeroPoly_pos (Nat.sub_pos_of_lt lt) ((Nat.sub_le b a).trans hb'),
        zeroPoly_pos h ha,sub_self]
  have eq : b - a = a := by
    have no : ¬ a < b := by
      intro lt
      obtain ⟨U,hu,cov⟩ := part.mp lt
      exact h (hit.mpr (mono hu.1 cov))
    omega
  rw [eq,sub_self]

theorem expression_eq {V : Finset ℕ} {k : ℕ} (hv : Valid V)
    (hb : ∀ d ∈ V, d ≤ 2^k) :
    expression V k = (((V.powersetCard k).filter Irred).card : ℚ) := by
  rw [expression,branch_eq,branch_eq,← sum_sub_distrib]
  have h : (((V.powersetCard k).filter Irred).card : ℚ) =
      ∑ _S ∈ (V.powersetCard k).filter Irred, (1:ℚ) := by simp
  rw [h,sum_filter]
  apply sum_congr rfl
  intro S hs
  obtain ⟨sub,hk⟩ := mem_powersetCard.mp hs
  rw [difference,ordinary]
  exact indicator (fun d hd => hv d (sub hd)) hk (fun d hd => hb d (sub hd))

#print axioms difference
#print axioms indicator
#print axioms expression_eq
end E1189.Moments
