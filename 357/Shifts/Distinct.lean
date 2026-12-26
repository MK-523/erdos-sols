import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
The moment on a finite additive group majorizes its contribution from
tuples with distinct entries and their permutations.
-/
open Finset
open scoped Classical
noncomputable section
namespace Power357
set_option maxHeartbeats 1500000

variable {G : Type*} [Fintype G] [DecidableEq G]

private def injWeight (b : G → ℝ) {k : ℕ} (f : Fin k → G) : ℝ :=
  if Function.Injective f then (∏ i, b (f i)) ^ 2 else 0

omit [Fintype G] in
private lemma injWeight_nn (b : G → ℝ) {k : ℕ} (f : Fin k → G) :
    0 ≤ injWeight b f := by
  unfold injWeight
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma add_entry (b : G → ℝ) {n : ℕ}
    (h : ∀ r, ((n:ℝ)+1) * b r ^ 2 ≤ (∑ z, b z ^ 2)/2)
    (f : Fin n → G) :
    ((∑ z, b z ^ 2)/2) * injWeight b f ≤
      ∑ r : G, injWeight b (Fin.cons r f : Fin (n+1) → G) := by
  by_cases hi : Function.Injective f
  · let A := (univ : Finset G) \ (univ.image f)
    have wt : ((n:ℝ)+1) * (∑ i, b (f i)^2) ≤ (n:ℝ) * ((∑ z, b z ^ 2)/2) := by
      rw [mul_sum]
      simpa using (sum_le_sum (s := univ) (fun i _ => h (f i)))
    have wn : 0 ≤ ∑ i, b (f i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have bound : (∑ i, b (f i)^2) ≤ (∑ z, b z ^ 2)/2 := by
      by_contra! hh
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hh.le)
      nlinarith [show 0 ≤ ∑ z, b z ^ 2 from sum_nonneg (fun _ _ => sq_nonneg _)]
    have rem : (∑ z, b z ^ 2)/2 ≤ ∑ z ∈ A, b z ^ 2 := by
      have e : (∑ z ∈ A, b z ^ 2) + (∑ z ∈ univ.image f, b z ^ 2) =
          ∑ z, b z ^ 2 := sum_sdiff (subset_univ _)
      rw [sum_image hi.injOn] at e
      linarith
    rw [injWeight, if_pos hi]
    calc
      _ ≤ (∑ z ∈ A, b z ^ 2) * (∏ i, b (f i)) ^ 2 :=
        mul_le_mul_of_nonneg_right rem (sq_nonneg _)
      _ = ∑ z ∈ A, injWeight b (Fin.cons z f : Fin (n+1) → G) := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro z hz
        have hz' : z ∉ Set.range f := by
          rintro ⟨i,rfl⟩
          exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
        have hcons : Function.Injective (Fin.cons z f : Fin (n+1) → G) :=
          Fin.cons_injective_iff.mpr ⟨hz',hi⟩
        rw [injWeight, if_pos hcons, Fin.prod_univ_succ, mul_pow]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => injWeight_nn _ _)
  · rw [injWeight, if_neg hi, mul_zero]
    exact sum_nonneg (fun _ _ => injWeight_nn _ _)

private lemma distinct_weight (b : G → ℝ) (k : ℕ)
    (h : ∀ r, k * b r ^ 2 ≤ (∑ z, b z ^ 2)/2) :
    ((∑ z, b z ^ 2)/2)^k ≤ ∑ f : Fin k → G, injWeight b f := by
  induction k with
  | zero =>
    have hf : ∀ f : Fin 0 → G, Function.Injective f :=
      fun _ i _ _ => Fin.elim0 i
    simp [injWeight,hf]
  | succ n ih =>
    push_cast at h
    have h' : ∀ r, n * b r ^ 2 ≤ (∑ z, b z ^ 2)/2 := by
      intro r
      nlinarith [h r,sq_nonneg (b r)]
    have pos : 0 ≤ (∑ z, b z ^ 2)/2 := by positivity
    calc
      _ = ((∑ z, b z ^ 2)/2) * ((∑ z, b z ^ 2)/2)^n := pow_succ' _ _
      _ ≤ ((∑ z, b z ^ 2)/2) * ∑ f : Fin n → G, injWeight b f :=
        mul_le_mul_of_nonneg_left (ih h') pos
      _ ≤ ∑ f : Fin n → G, ∑ r, injWeight b (Fin.cons r f : Fin (n+1) → G) := by
        rw [mul_sum]
        exact sum_le_sum (fun f _ => add_entry b h f)
      _ = _ := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G)) (injWeight b)]
        rw [Fintype.sum_prod_type_right]
        rfl

variable [AddCommGroup G]

private def pack (b : G → ℝ) (k : ℕ) (x : G) : ℝ :=
  ∑ f : Fin k → G, if (∑ i, f i) = x then ∏ i, b (f i) else 0

private lemma permutations (b : G → ℝ) (hb : ∀ r, 0 ≤ b r)
    {k : ℕ} (f : Fin k → G) :
    k.factorial * injWeight b f ≤ pack b k (∑ i, f i) * ∏ i, b (f i) := by
  have nn : ∀ (x : G) (g : Fin k → G),
      0 ≤ if (∑ i, g i) = x then ∏ i, b (g i) else 0 := by
    intro x g
    split
    · exact prod_nonneg (fun i _ => hb _)
    · exact le_rfl
  have nnf : 0 ≤ ∏ i, b (f i) := prod_nonneg (fun _ _ => hb _)
  by_cases hi : Function.Injective f
  · let ff (σ : Equiv.Perm (Fin k)) : Fin k → G := fun i => f (σ i)
    have hf : Function.Injective ff := by
      intro σ τ eq
      apply Equiv.ext
      intro i
      exact hi (congrFun eq i)
    have coeff : k.factorial * (∏ i, b (f i)) ≤ pack b k (∑ i, f i) := by
      calc
        _ = ∑ _σ : Equiv.Perm (Fin k), ∏ i, b (f i) := by
          simp [Fintype.card_perm]
        _ = ∑ g ∈ univ.image ff, if (∑ i, g i) = (∑ i, f i) then ∏ i, b (g i) else 0 := by
          rw [sum_image hf.injOn]
          refine sum_congr rfl ?_
          intro σ _
          have hs : (∑ i, ff σ i) = ∑ i, f i := Equiv.sum_comp σ f
          rw [if_pos hs]
          exact (Equiv.prod_comp σ (fun i => b (f i))).symm
        _ ≤ pack b k (∑ i, f i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _ _)
    rw [injWeight, if_pos hi, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right coeff nnf
  · rw [injWeight, if_neg hi, mul_zero]
    exact mul_nonneg (sum_nonneg (fun _ _ => nn _ _)) nnf

/-- Lower moment bound from the permutations of tuples with distinct entries. -/
theorem distinct_moment (b : G → ℝ) (k : ℕ) (hb : ∀ r, 0 ≤ b r)
    (h : ∀ r, k * b r ^ 2 ≤ (∑ z, b z ^ 2)/2) :
    k.factorial * (((∑ z, b z ^ 2)/2)^k) ≤
      ∑ x : G, (∑ f : Fin k → G, if (∑ i, f i) = x then ∏ i, b (f i) else 0)^2 := by
  calc
    _ ≤ k.factorial * ∑ f : Fin k → G, injWeight b f :=
      mul_le_mul_of_nonneg_left (distinct_weight b k h) (Nat.cast_nonneg _)
    _ ≤ ∑ f : Fin k → G, pack b k (∑ i, f i) * ∏ i, b (f i) := by
      rw [mul_sum]
      exact sum_le_sum (fun f _ => permutations b hb f)
    _ = ∑ f : Fin k → G, ∑ x : G, if (∑ i, f i) = x then
        pack b k x * (∏ i, b (f i)) else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro x _
      change _ = pack b k x ^ 2
      rw [pow_two]
      conv_rhs => rhs; unfold pack
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro f _
      rw [mul_ite, mul_zero]

#print axioms Power357.distinct_moment
end Power357
