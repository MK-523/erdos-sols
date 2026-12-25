import SharpMarginalValue
/-! # Joint slot and prime distribution in a medium group -/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
open SharpMoment.Test
set_option maxHeartbeats 1700000
variable {S Q : Type} [Fintype S] [Fintype Q] [DecidableEq Q] {N : ℕ}
variable {W : Q → Type} [∀ q, Fintype (W q)]
variable (A : ∀ q, Local S (W q) N)


abbrev Outcome (S : Type) (W : Q → Type) := S × (∀ q, W q)

def joint (y : Outcome S W) : ℚ :=
  (∏ q, (A q).prob y.1 (y.2 q)) / Fintype.card S

omit [DecidableEq Q] in
theorem joint_nn (y : Outcome S W) : 0 ≤ joint A y :=
  div_nonneg (prod_nonneg fun q _ => (A q).prob_nn _ _) (Nat.cast_nonneg _)

omit [DecidableEq Q] in
theorem joint_free {y : Outcome S W} (h : 0 < joint A y) (q : Q) :
    y.2 q ∈ (A q).free y.1 := by
  apply (A q).in_free
  by_contra! he
  have eq := le_antisymm he ((A q).prob_nn _ _)
  have pr : ∏ j, (A j).prob y.1 (y.2 j) = 0 := prod_eq_zero (mem_univ q) eq
  simp [joint,pr] at h

theorem joint_norm (hs : 0 < Fintype.card S) : ∑ y, joint A y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,div_eq_mul_inv,← sum_mul,← Fintype.prod_sum,Local.prob_sum,prod_const_one]
  simp [(Nat.cast_pos (α:=ℚ)).mpr hs |>.ne']

theorem single_slot (s : S) (q : Q) (v : W q) :
    (∑ w : ∀ j, W j, (∏ j, (A j).prob s (w j)) * (if w q = v then (1:ℚ) else 0)) =
      (A q).prob s v := by
  let mark (j : Q) (u : W j) : ℚ :=
    if e : j = q then (if e ▸ u = v then 1 else 0) else 1
  have evalm (w : ∀ j, W j) :
      (∏ j, mark j (w j)) = if w q = v then 1 else 0 := by
    rw [prod_eq_single_of_mem q (mem_univ _)]
    · simp [mark]
    · intro j _ h
      simp [mark,h]
  calc
    _ = ∑ w : ∀ j, W j, ∏ j, ((A j).prob s (w j) * mark j (w j)) := by
      simp only [prod_mul_distrib,evalm]
    _ = ∏ j, ∑ u, (A j).prob s u * mark j u := (Fintype.prod_sum (κ:=W) (fun j u => (A j).prob s u * mark j u)).symm
    _ = _ := by
      rw [prod_eq_single_of_mem q (mem_univ _)]
      · simp [mark]
      · intro j _ h
        simp [mark,h,Local.prob_sum]

theorem joint_atom (q : Q) (v : W q) :
    (∑ y, joint A y * if y.2 q = v then (1:ℚ) else 0) = (A q).marginal v := by
  rw [Fintype.sum_prod_type]
  simp only [joint,Local.marginal,div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  rw [← single_slot A s q v, sum_mul]
  exact sum_congr rfl fun w _ => mul_right_comm _ _ _

theorem joint_dom (q : Q) (v : W q) (mark : Outcome S W → ℚ)
    (one : ∀ y, mark y ≤ 1) (support : ∀ y, y.2 q ≠ v → mark y = 0) :
    (∑ y, joint A y * mark y) ≤ (A q).marginal v := by
  rw [← joint_atom A q v]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (joint_nn A y)
  by_cases he : y.2 q = v
  · rw [if_pos he]; exact one y
  · rw [if_neg he,support y he]

theorem joint_upper (q : Q) (v : W q) (mark : Outcome S W → ℚ)
    (one : ∀ y, mark y ≤ 1) (support : ∀ y, y.2 q ≠ v → mark y = 0) :
    (∑ y, joint A y * mark y) ≤ 1 / N :=
  (joint_dom A q v mark one support).trans ((A q).upper v)

theorem joint_loss (q : Q) (v : W q) (mark : Outcome S W → ℚ)
    (one : ∀ y, mark y ≤ 1) (support : ∀ y, y.2 q ≠ v → mark y = 0)
    (h : ∀ s, (A q).eligible s → 2 ≤ ((A q).free s).card) :
    (∑ y, joint A y * mark y) ≤ 3/4 * (1 / N) :=
  (joint_dom A q v mark one support).trans ((A q).damage h v)

#print axioms joint_norm
#print axioms joint_upper
#print axioms joint_loss
end E1189.SharpMarginal
