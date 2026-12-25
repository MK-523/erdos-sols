import SharpMomentStep

/-! # Conditional high moments

The support of a label may range over arbitrary subsets up to size D. Given
any d successful constraints, at most dD coordinates are already prescribed.
The resulting bound only uses the sum of atom caps and the maximum number of
labels per support, so no estimate counting medium-group subsets is required.
-/
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}
variable {W : Q → Type} [∀ q, Fintype (W q)]
namespace Test
variable (T : Test Q L W)

variable {a : Q → ℚ} {f : ∀ q, W q → ℚ}

/-- Power expansion by peeling off one label. -/
theorem peel (f : ∀ q, W q → ℚ) (d : ℕ) :
    (∑ w, wt f w * T.X w ^ (d+1)) =
      ∑ i ∈ T.labels, ∑ w, wt (T.step f i) w * T.X w ^ d := by
  rw [sum_comm (s:=T.labels)]
  apply sum_congr rfl
  intro w _
  rw [pow_succ',← sum_mul]
  simp only [T.wt_step,← mul_sum]
  exact (mul_assoc _ _ _).symm

theorem moment_aux (ha : ∀ q, 0 ≤ a q)
    (hm : Multiplicity T.labels T.supp N) (hw : ∀ i ∈ T.labels, (T.supp i).card ≤ D)
    (d : ℕ) (S : Finset Q) (hsize : S.card + d * D ≤ r * D)
    (hf : ∀ q v, 0 ≤ f q v) (h : T.Fresh a f S) :
    (∑ w, wt f w * T.X w ^ d) ≤ mass f * B a D N r ^ d := by
  induction d generalizing S f with
  | zero => simp only [pow_zero,mul_one,wt,mass,Fintype.prod_sum,le_refl]
  | succ d ih =>
    rw [T.peel,pow_succ']
    have b := B_nn a ha D N r
    have sz (i : L) (hi : i ∈ T.labels) : (S ∪ T.supp i).card + d * D ≤ r * D := by
      have := card_union_le S (T.supp i)
      have := hw i hi
      rw [Nat.succ_mul] at hsize
      omega
    calc
      _ ≤ ∑ i ∈ T.labels, mass (T.step f i) * B a D N r ^ d :=
        sum_le_sum fun i hi => ih _ (sz i hi) (T.step_nn hf i) (T.fresh_step h i)
      _ ≤ ∑ i ∈ T.labels, (mass f * ∏ q ∈ T.supp i, conditioned a S q) * B a D N r ^ d :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (T.mass_step hf h i hi) (pow_nonneg b d)
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (T.budget a ha hm hw S (by omega)) (mass_nn hf)) (pow_nonneg b d)

/-- The original product distribution with no exposed coordinates. -/
theorem moment (ha : ∀ q, 0 ≤ a q)
    (hm : Multiplicity T.labels T.supp N) (hw : ∀ i ∈ T.labels, (T.supp i).card ≤ D)
    (hf : ∀ q v, 0 ≤ f q v) (h : T.Fresh a f ∅) (r : ℕ) :
    (∑ w, wt f w * T.X w ^ r) ≤ mass f * B a D N r ^ r :=
  T.moment_aux ha hm hw r ∅ (by simp) hf h

omit [DecidableEq Q] [Fintype Q] [∀ q, Fintype (W q)] in
theorem X_nn (w : ∀ q, W q) : 0 ≤ T.X w :=
  sum_nonneg fun i _ => prod_nonneg fun q _ => T.nn i q (w q)

omit [DecidableEq Q] [∀ q, Fintype (W q)] in
theorem wt_nn (hf : ∀ q v, 0 ≤ f q v) (w : ∀ q, W q) : 0 ≤ wt f w :=
  prod_nonneg fun q _ => hf q (w q)

#print axioms moment
end Test
end E1189.SharpMoment
