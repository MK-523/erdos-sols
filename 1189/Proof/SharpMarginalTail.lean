import SharpMarginalCaps

/-! # The same law gives the sharp atom estimates and the simultaneous tail -/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
open SharpMoment SharpMoment.Test
set_option maxHeartbeats 2300000
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable (A : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))

variable {P L : Type} [Fintype P] (tests : P → Test (Sigma Q) L W)
variable {D N r : ℕ} {x U : ℚ}

def good (U : ℚ) : Finset (Joint A) :=
  (univ.filter fun y => (split A y).2 ∉ bad tests (U^2)).filter
    fun y => 0 < wt (groupLaw A) y

theorem good_free {y : Joint A} (hy : y ∈ good A tests U)
    (j : J) (q : Q j) : (y j).2 q ∈ (A j).free (y j).1 q := by
  have hypos := (mem_filter.mp hy).2
  apply (A j).law_free
  by_contra! h
  have hj : groupLaw A j (y j) = 0 := le_antisymm h ((A j).law_nn _)
  exact (ne_of_gt hypos) (prod_eq_zero (mem_univ j) hj)

theorem good_bound {y : Joint A} (hy : y ∈ good A tests U)
    (p : P) : (tests p).X (split A y).2 ≤ U^2 := by
  have h := (mem_filter.mp (mem_filter.mp hy).1).2
  exact not_lt.mp fun lt => h (mem_filter.mpr ⟨mem_univ _,p,lt⟩)

theorem tail (hx : 0 < x) (hu : 0 < U) (hc : (Fintype.card P : ℚ) ≤ x)
    (large : x^6 ≤ U^r)
    (hm : ∀ p, Multiplicity (tests p).labels (tests p).supp N)
    (hw : ∀ p, ∀ i ∈ (tests p).labels, ((tests p).supp i).card ≤ D)
    (hp : ∀ p, (tests p).Pointwise)
    (small : (N:ℚ) * (1 + (r * D : ℕ) + (Fintype.card J:ℚ)*(5/4))^D ≤ U) :
    1 - 1/x^5 ≤ ∑ y ∈ good A tests U, wt (groupLaw A) y := by
  have bs (s : Slots A) : B (cost A s) D N r ≤ U := by
    apply le_trans _ small
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _))
      (sum_nonneg fun z _ => cost_nn A s z)) (add_le_add_right (cost_sum A s) _) _
  have mix := mixture tests x U hx.le hu hc large hm hw hp (cost A) (freq A) (uniform A)
    (uniform_nn A) (uniform_norm A) (cost_nn A)
    (fun s z => ((A z.1).choice z.2).prob_nn (s z.1)) (cost_cap A)
    (fun s z => ((A z.1).choice z.2).prob_sum (s z.1)) bs
  rw [← total A (bad tests (U^2))] at mix
  have ex := (le_div_iff₀ (pow_pos hx 5)).mpr mix
  let valid : Joint A → Prop := fun y => (split A y).2 ∈ bad tests (U^2)
  have e := sum_filter_add_sum_filter_not univ valid (wt (groupLaw A))
  rw [groupLaw_norm A] at e
  have eq : (∑ y ∈ good A tests U, wt (groupLaw A) y) =
      ∑ y : Joint A with ¬ valid y, wt (groupLaw A) y := by
    unfold good
    apply sum_subset (filter_subset _ _)
    intro y hy hny
    have hn : ¬ 0 < wt (groupLaw A) y := fun hit => hny (mem_filter.mpr ⟨hy,hit⟩)
    exact le_antisymm (not_lt.mp hn) (wt_nn (f:=groupLaw A) (fun j v => (A j).law_nn v) y)
  rw [eq]
  apply (sub_le_iff_le_add).mpr
  rw [add_comm]
  exact e.symm.le.trans (add_le_add_left ex _)

#print axioms good_free
#print axioms good_bound
#print axioms tail
end E1189.SharpMarginal
