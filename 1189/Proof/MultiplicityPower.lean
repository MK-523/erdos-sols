import Multiplicity

/-!
# Integer certificate for the exponential multiplicity estimate

For each selected row of size n, reserve up to floor(0.0019 n)
multipliers and provide at least n + floor(0.0019 n) choices. When
these rows carry at least 48% of all labels including the base, the
number N of resulting distinct modulus sets satisfies N^130 ≥ 2^k.
This integer statement avoids taking logarithms.
-/
namespace E1189.Chain
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {L : Type} [Fintype L] {D W : ℕ} {d q : L → ℕ}
variable {supply must : ℕ → Finset ℕ}

def slack (n : ℕ) := n * 19 / 10000

theorem power_choose {n m : ℕ} (h : 513 * m ≤ n) :
    512 ^ m ≤ n.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : 512 * (m+1) ≤ n - m := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [Nat.choose_succ_right_eq,pow_succ,mul_assoc]
    exact Nat.mul_le_mul (ih (by omega)) step

theorem single_row {n total forced : ℕ} (abundant : n + slack n ≤ total)
    (reserve : forced ≤ slack n) :
    512 ^ slack n ≤ (total - forced).choose (n - forced) := by
  have small : 513 * slack n ≤ n := by unfold slack; omega
  have room := power_choose small
  apply le_trans _ (Nat.choose_le_choose (n-forced)
    (show n-forced + slack n ≤ total-forced by omega))
  rw [Nat.choose_symm_add]
  exact room.trans (Nat.choose_le_choose _ (by omega))

/-- Selected rows have spare multipliers. For all other rows one
choice suffices. -/
theorem Stock.spare (st : Stock D W q supply must) (T : Finset ℕ)
    (sub : T ⊆ rows q)
    (abundant : ∀ r ∈ T, (labels q r).card + slack (labels q r).card ≤ (supply r).card)
    (reserve : ∀ r ∈ T, (must r).card ≤ slack (labels q r).card) :
    512 ^ (∑ r ∈ T, slack (labels q r).card) ≤ multiplicity q supply must := by
  unfold multiplicity
  apply le_trans _ (prod_le_prod_of_subset_of_one_le' sub ?_)
  · rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun r hr => single_row (abundant r hr) (reserve r hr))
  · intro r hr _
    exact Nat.choose_pos (Nat.sub_le_sub_right (st.upper r hr) _)

theorem exponent {T : Finset ℕ} {k : ℕ}
    (large : ∀ r ∈ T, 10000 ≤ (labels q r).card)
    (density : 48*k ≤ 100 * ∑ r ∈ T, (labels q r).card) :
    k ≤ 9 * (∑ r ∈ T, slack (labels q r).card) * 130 := by
  have cap : 18 * (∑ r ∈ T, (labels q r).card) ≤ 10000 * (∑ r ∈ T, slack (labels q r).card) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro r hr
    have := large r hr
    unfold slack
    omega
  omega

theorem Stock.exponential (st : Stock D W q supply must) (T : Finset ℕ) {k : ℕ}
    (sub : T ⊆ rows q)
    (large : ∀ r ∈ T, 10000 ≤ (labels q r).card)
    (density : 48*k ≤ 100 * ∑ r ∈ T, (labels q r).card)
    (abundant : ∀ r ∈ T, (labels q r).card + slack (labels q r).card ≤ (supply r).card)
    (reserve : ∀ r ∈ T, (must r).card ≤ slack (labels q r).card) :
    2 ^ k ≤ multiplicity q supply must ^ 130 := by
  have bound := Nat.pow_le_pow_left (st.spare T sub abundant reserve) 130
  rw [show 512 = 2^9 by decide,← pow_mul,← pow_mul] at bound
  have exp := exponent large density
  rw [Nat.mul_assoc] at exp
  exact le_trans (Nat.pow_le_pow_right (by decide) exp) bound

#print axioms Stock.exponential

/-- Numerical end product. All constraints hold on the same finite
set of irreducible witnesses. -/
theorem Stock.exponential_count (st : Stock D W q supply must)
    {B : Finset ℕ} (top : Top D q must) (b : Base D B)
    (real : Realized q) (ess : Essential q) {x : ℕ}
    (hb : ∀ m ∈ B, m ≤ x) (ho : ∀ r ∈ rows q, ∀ m ∈ supply r, m * r ≤ x)
    (T : Finset ℕ) (sub : T ⊆ rows q)
    (large : ∀ r ∈ T, 10000 ≤ (labels q r).card)
    (density : 48*(B.card + Fintype.card L) ≤ 100 * ∑ r ∈ T, (labels q r).card)
    (abundant : ∀ r ∈ T, (labels q r).card + slack (labels q r).card ≤ (supply r).card)
    (reserve : ∀ r ∈ T, (must r).card ≤ slack (labels q r).card) :
    2 ^ (B.card + Fintype.card L) ≤
      ((familyAt (B.card + Fintype.card L) x).filter
        fun S => reciprocal B + requiredMass q must ≤ reciprocal S).card ^ 130 :=
  (st.exponential T sub large density abundant reserve).trans
    (Nat.pow_le_pow_left (st.count top b real ess hb ho) _)

#print axioms Stock.exponential_count
end E1189.Chain

