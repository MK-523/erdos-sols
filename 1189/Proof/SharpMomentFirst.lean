import SharpMomentMixture

/-! # First moment with a strict deficit

For this file a coordinate is a whole independent medium group. Its outcome
may include its selector and all its prime values. The marginal hit bound
1/N(j) is enough. Coincident prescriptions are permitted. A label that fails
a multiplier condition is absent from the list of passing candidates.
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

variable {f : ∀ q, W q → ℚ} {a : Q → ℚ} {i : L}

/-- Product of the independent per-group hit bounds. -/
def price (a : Q → ℚ) (S : Finset Q) := ∏ q ∈ S, a q

def event (i : L) (w : ∀ q, W q) : ℚ := ∏ q ∈ T.supp i, T.mark i q (w q)

def active (live : Finset L) (w : ∀ q, W q) : ℚ :=
  ∑ i ∈ T.labels, if i ∈ live then T.event i w else 0

def cost (f : ∀ q, W q → ℚ) (live : Finset L) (i : L) : ℚ :=
  if i ∈ live then ∑ w, wt f w * T.event i w else 0

theorem active_sum (live : Finset L) (f : ∀ q, W q → ℚ) :
    (∑ w, wt f w * T.active live w) = ∑ i ∈ T.labels, T.cost f live i := by
  simp only [active,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ live <;> simp [hi,cost]

theorem event_sum (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (h : ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ a q) :
    (∑ w, wt f w * T.event i w) ≤ price a (T.supp i) := by
  simp only [event,← T.wt_step]
  simp only [wt,← Fintype.prod_sum]
  calc
    _ ≤ ∏ q, (if q ∈ T.supp i then a q else 1) := by
      apply prod_le_prod (fun q _ => sum_nonneg fun v _ => T.step_nn hf i q v)
      intro q _
      by_cases hq : q ∈ T.supp i
      · simpa only [step,if_pos hq] using h q hq
      · simp [step,hq,norm]
    _ = _ := by rw [prod_ite_mem,univ_inter];rfl

theorem cost_le (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (ha : ∀ q, 0 ≤ a q) (live : Finset L)
    (h : ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ a q) :
    T.cost f live i ≤ price a (T.supp i) := by
  by_cases hil : i ∈ live
  · rw [cost,if_pos hil]
    exact T.event_sum hf norm h
  · rw [cost,if_neg hil]
    exact prod_nonneg fun q _ => ha q

theorem cost_loss (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (ha : ∀ q, 0 ≤ a q) (live : Finset L)
    (h : ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ a q)
    (loss : i ∉ live ∨ ∃ j ∈ T.supp i, (∑ v, f j v * T.mark i j v) ≤ 3/4 * a j) :
    T.cost f live i ≤ 3/4 * price a (T.supp i) := by
  by_cases hil : i ∈ live
  · rw [cost,if_pos hil]
    obtain ⟨j,hj,capj⟩ := loss.resolve_left (not_not.mpr hil)
    let b : Q → ℚ := fun q => if q = j then 3/4 * a j else a q
    have cap (q : Q) (hq : q ∈ T.supp i) : (∑ v, f q v * T.mark i q v) ≤ b q := by
      by_cases e : q = j
      · subst q; simpa [b] using capj
      · simpa [b,e] using h q hq
    apply (T.event_sum hf norm cap).trans
    rw [price,price,← mul_prod_erase _ b hj,← mul_prod_erase _ a hj,← mul_assoc]
    have e : (∏ q ∈ (T.supp i).erase j, b q) = ∏ q ∈ (T.supp i).erase j, a q :=
      prod_congr rfl fun _ hq => if_neg (mem_erase.mp hq).1
    rw [e,show b j = 3/4 * a j from if_pos rfl]
  · rw [cost,if_neg hil]
    exact mul_nonneg (by norm_num) (prod_nonneg fun q _ => ha q)

theorem first (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (ha : ∀ q, 0 ≤ a q) (live : Finset L)
    (h : ∀ i ∈ T.labels, ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ a q) :
    (∑ w, wt f w * T.active live w) ≤ ∑ i ∈ T.labels, price a (T.supp i) := by
  rw [T.active_sum]
  exact sum_le_sum fun i hi => T.cost_le hf norm ha live (h i hi)

theorem deficit {x : ℚ}
    (hf : ∀ q v, 0 ≤ f q v) (norm : ∀ q, ∑ v, f q v = 1)
    (ha : ∀ q, 0 ≤ a q) (live : Finset L)
    (h : ∀ i ∈ T.labels, ∀ q ∈ T.supp i, (∑ v, f q v * T.mark i q v) ≤ a q)
    (hi : i ∈ T.labels) (big : 1/x ≤ price a (T.supp i))
    (loss : i ∉ live ∨ ∃ j ∈ T.supp i, (∑ v, f j v * T.mark i j v) ≤ 3/4 * a j) :
    (∑ w, wt f w * T.active live w) + 1/(4*x) ≤ ∑ i ∈ T.labels, price a (T.supp i) := by
  rw [T.active_sum,← sum_erase_add T.labels _ hi,
    ← sum_erase_add T.labels (fun k => price a (T.supp k)) hi,add_assoc]
  apply add_le_add (sum_le_sum fun k hk => T.cost_le hf norm ha live (h k (mem_erase.mp hk).2))
  have bound := T.cost_loss hf norm ha live (h i hi) loss
  have eq : 1/(4*x) = (1/x)/4 := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv];ring
  rw [eq]
  linarith

#print axioms first
#print axioms deficit
end Test
end E1189.SharpMoment
