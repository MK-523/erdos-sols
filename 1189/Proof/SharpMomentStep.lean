import SharpMomentSupport
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}


variable {W : Q → Type} [∀ q, Fintype (W q)]

/-- Each label only depends on one prescribed value per coordinate in its support.
A missing label can be removed, and a target outside the free set can use the
constantly zero function at that coordinate. -/
structure Test (Q L : Type) (W : Q → Type) where
  labels : Finset L
  supp : L → Finset Q
  mark : L → ∀ q, W q → ℚ
  nn : ∀ i q v, 0 ≤ mark i q v
  le_one : ∀ i q v, mark i q v ≤ 1

namespace Test

variable (T : Test Q L W)

/-- Number of compatible hits under a particular choice. -/
def X (w : ∀ q, W q) : ℚ :=
  ∑ i ∈ T.labels, ∏ q ∈ T.supp i, T.mark i q (w q)

/-- Multiplying a product measure by one hit preserves its product form,
without normalization even for histories of zero mass. -/
def step (f : ∀ q, W q → ℚ) (i : L) (q : Q) (v : W q) : ℚ :=
  f q v * (if q ∈ T.supp i then T.mark i q v else 1)

def mass (f : ∀ q, W q → ℚ) := ∏ q, ∑ v, f q v

def wt (f : ∀ q, W q → ℚ) (w : ∀ q, W q) := ∏ q, f q (w q)

def conditioned (a : Q → ℚ) (S : Finset Q) (q : Q) : ℚ :=
  if q ∈ S then 1 else a q

def B (a : Q → ℚ) (D N r : ℕ) : ℚ :=
  N * (1 + (r * D : ℕ) + ∑ q, a q)^D

omit [DecidableEq Q] in
theorem B_nn (a : Q → ℚ) (ha : ∀ q, 0 ≤ a q) (D N r : ℕ) : 0 ≤ B a D N r := by
  unfold B
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg
    (add_nonneg zero_le_one (Nat.cast_nonneg _)) (sum_nonneg fun q _ => ha q)) _)

omit [DecidableEq Q] in
theorem mass_nn {f : ∀ q, W q → ℚ} (hf : ∀ q v, 0 ≤ f q v) : 0 ≤ mass f :=
  prod_nonneg fun q _ => sum_nonneg fun v _ => hf q v

omit [Fintype Q] [∀ q, Fintype (W q)] in
theorem step_nn {f : ∀ q, W q → ℚ} (hf : ∀ q v, 0 ≤ f q v) (i : L) (q : Q) (v : W q) :
    0 ≤ T.step f i q v := by
  unfold step
  apply mul_nonneg (hf q v)
  split
  · exact T.nn _ _ _
  · exact zero_le_one

omit [∀ q, Fintype (W q)] in
theorem wt_step (f : ∀ q, W q → ℚ) (i : L) (w : ∀ q, W q) :
    wt (T.step f i) w = wt f w * ∏ q ∈ T.supp i, T.mark i q (w q) := by
  simp only [wt,step,prod_mul_distrib,prod_ite_mem,univ_inter]

/-- Marginal bound on each unexposed coordinate, relative to the
total mass there. No independence needs to be inferred from history. -/
def Fresh (a : Q → ℚ) (f : ∀ q, W q → ℚ) (S : Finset Q) : Prop :=
  ∀ i ∈ T.labels, ∀ q ∈ T.supp i, q ∉ S →
    (∑ v, f q v * T.mark i q v) ≤ (∑ v, f q v) * a q

omit [Fintype Q] in
theorem fresh_step {a : Q → ℚ} {f : ∀ q, W q → ℚ} {S : Finset Q}
    (h : T.Fresh a f S) (i : L) : T.Fresh a (T.step f i) (S ∪ T.supp i) := by
  intro j hj q hq nq
  have old : q ∉ S := fun he => nq (mem_union_left _ he)
  have new : q ∉ T.supp i := fun he => nq (mem_union_right _ he)
  simpa only [step,if_neg new,mul_one] using h j hj q hq old

theorem mass_step {a : Q → ℚ} {f : ∀ q, W q → ℚ} {S : Finset Q}
    (hf : ∀ q v, 0 ≤ f q v) (h : T.Fresh a f S) (i : L) (hi : i ∈ T.labels) :
    mass (T.step f i) ≤ mass f * ∏ q ∈ T.supp i, conditioned a S q := by
  calc
    _ ≤ ∏ q, ((∑ v, f q v) * if q ∈ T.supp i then conditioned a S q else 1) := by
      apply prod_le_prod (fun q _ => sum_nonneg fun v _ => T.step_nn hf i q v)
      intro q _
      by_cases hq : q ∈ T.supp i
      · simp only [step,hq,if_true,conditioned]
        split
        · rw [mul_one]
          exact sum_le_sum fun v _ => mul_le_of_le_one_right (hf q v) (T.le_one i q v)
        · next n => exact h i hi q hq n
      · simp [step,hq]
    _ = _ := by simp only [prod_mul_distrib,prod_ite_mem,univ_inter,mass]

omit [∀ q, Fintype (W q)] in
theorem budget (a : Q → ℚ) (ha : ∀ q, 0 ≤ a q)
    (hm : Multiplicity T.labels T.supp N) (hw : ∀ i ∈ T.labels, (T.supp i).card ≤ D)
    (S : Finset Q) (sz : S.card ≤ r * D) :
    (∑ i ∈ T.labels, ∏ q ∈ T.supp i, conditioned a S q) ≤ B a D N r := by
  have nn (q : Q) : 0 ≤ conditioned a S q := by unfold conditioned; split; exact zero_le_one; exact ha _
  apply (sum_products _ nn _ _ hm hw).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg fun q _ => nn q))
  rw [add_assoc]
  apply add_le_add_right
  calc
    _ ≤ ∑ q, ((if q ∈ S then (1:ℚ) else 0) + a q) := by
      apply sum_le_sum
      intro q _
      by_cases hh : q ∈ S
      · simp [conditioned,hh,ha q]
      · simp [conditioned,hh]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_mem,univ_inter]
      simpa using add_le_add_left ((Nat.cast_le (α:=ℚ)).mpr sz) (∑ q, a q)

#print axioms mass_step
#print axioms budget
end Test
end E1189.SharpMoment
