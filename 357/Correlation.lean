import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Distinct ordered representations of each nonzero difference. -/
def Thin (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    x-y = u-v → x ≠ y → x = u ∧ y = v

def coeff (A : Finset G) (r : G) : ℂ := ∑ x ∈ A, ZMod.stdAddChar (r*x)

def cross (A B : Finset G) (r : G) : ℂ := coeff A r * conj (coeff B r)

def hits (A B C D : Finset G) (t : G) : ℕ :=
  ∑ x ∈ A ×ˢ B, ∑ y ∈ C ×ˢ D, if x.1-x.2-(y.1-y.2)=t then 1 else 0

lemma flip (x : G) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n];exact NeZero.pos N),
    AddChar.inv_apply]

lemma expand (A B : Finset G) (r : G) :
    cross A B r = ∑ x ∈ A ×ˢ B, ZMod.stdAddChar (r*(x.1-x.2)) := by
  simp only [cross, coeff, map_sum, sum_product, flip, mul_sub]
  rw [sum_mul]
  simp only [mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul]

lemma phase (x y t r : G) :
    ZMod.stdAddChar (r*x) * conj (ZMod.stdAddChar (r*y)) *
      conj (ZMod.stdAddChar (r*t)) = ZMod.stdAddChar (r*(x-y-t)) := by
  simp only [flip,mul_sub]
  simp only [sub_eq_add_neg,AddChar.map_add_eq_mul]

def signal (A B C D : Finset G) (r : G) :=
  cross A B r * conj (cross C D r)


lemma count_four (A B C D : Finset G) (t : G) :
    ∑ r : G, signal A B C D r * conj (ZMod.stdAddChar (r*t)) =
      (N:ℂ) * hits A B C D t := by
  unfold signal
  simp only [expand,map_sum,sum_mul]
  simp only [mul_sum,sum_mul,phase]
  rw [sum_comm]
  unfold hits
  simp only [Nat.cast_sum, mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),ZMod.card]
  simp [sub_eq_zero]

lemma norm_square (A B : Finset G) :
    ∑ r : G, ‖cross A B r‖ ^ 2 = (N:ℝ)*hits A B A B 0 := by
  apply Complex.ofReal_injective
  have h := count_four A B A B 0
  simp only [signal, mul_zero, AddChar.map_zero_eq_one,map_one,mul_one,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact h


def rep (A : Finset G) (d : G) :=
  ((A ×ˢ A).filter (fun p => p.1-p.2 = d)).card

omit [NeZero N] in
lemma rep_zero (A : Finset G) : rep A 0 = A.card := by
  simp only [rep,card_filter,sum_product,sub_eq_zero,sum_ite_eq]
  simp

omit [NeZero N] in
lemma one_rep {A : Finset G} (h : Thin A) {d : G} (hd : d ≠ 0) : rep A d ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ hab ⟨c,f⟩ hcf
  simp only [mem_filter,mem_product] at hab hcf
  have t : a ≠ b := by
    intro e
    exact hd (hab.2.symm.trans (sub_eq_zero.mpr e))
  have z := h a hab.1.1 b hab.1.2 c hcf.1.1 f hcf.1.2 (hab.2.trans hcf.2.symm) t
  exact Prod.ext z.1 z.2

omit [NeZero N] in
lemma recount (A B : Finset G) :
    hits A B A B 0 = ∑ b ∈ B, ∑ d ∈ B, rep A (b-d) := by
  simp only [hits,rep,card_filter,sum_product]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [show (∑ a ∈ A, ∑ c ∈ A, ∑ d ∈ B, if a-b-(c-d)=0 then 1 else (0:ℕ)) =
      ∑ a ∈ A, ∑ d ∈ B, ∑ c ∈ A, if a-b-(c-d)=0 then 1 else 0 from
        sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm]
  refine sum_congr rfl (fun d _ => sum_congr rfl (fun a _ => sum_congr rfl (fun c _ => ?_)))
  have he : a-b-(c-d) = a-c-(b-d) := by ring
  simp only [he,sub_eq_zero]


omit [NeZero N] in
lemma hbound {A : Finset G} (h : Thin A) (B : Finset G) :
    hits A B A B 0 ≤ B.card * (A.card+B.card) := by
  rw [recount]
  calc
    _ ≤ ∑ b ∈ B, ∑ d ∈ B, ((if b = d then A.card else 0) + 1) := by
      refine sum_le_sum fun b _ => sum_le_sum fun d _ => ?_
      by_cases e : b=d
      · simp [e,rep_zero]
      · rw [if_neg e,zero_add]
        exact one_rep h (sub_ne_zero.mpr e)
    _ = _ := by
      rw [← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun b hb => ?_
      simp [sum_add_distrib,hb]

theorem mixed {A : Finset G} (h : Thin A) (B : Finset G) :
    ∑ r : G, ‖cross A B r‖ ^ 2 ≤ (N:ℝ)*B.card*(A.card+(B.card:ℝ)) := by
  rw [norm_square,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hbound h B


lemma abs_cross (A B : Finset G) (r : G) : ‖cross A B r‖ = ‖coeff A r‖ * ‖coeff B r‖ := by
  simp [cross]

lemma summands (A B C D T : Finset G) (r : G) :
    ‖signal A B C D r * conj (coeff T r)‖ =
      ‖coeff A r‖ * (‖cross B C r‖ * ‖cross D T r‖) := by
  simp [signal,abs_cross]
  ring

def omitted (A B C D : Finset G) (R : Finset G) (t : G) :=
  ∑ r ∈ R, signal A B C D r * conj (ZMod.stdAddChar (r*t))

lemma add_omitted (A B C D T R : Finset G) :
    (∑ t ∈ T, omitted A B C D R t) = ∑ r ∈ R, signal A B C D r * conj (coeff T r) := by
  unfold omitted coeff
  rw [sum_comm]
  simp only [map_sum,mul_sum]


theorem tail_square {A B C D : Finset G} (T R : Finset G)
    (hB : Thin B) (hD : Thin D) {s : ℝ} (hs : 0 ≤ s)
    (small : ∀ r ∈ R, ‖coeff A r‖ ≤ s) :
    ‖∑ t ∈ T, omitted A B C D R t‖ ^ 2 ≤
      s^2 * ((N:ℝ)*C.card*(B.card+(C.card:ℝ))) *
        ((N:ℝ)*T.card*(D.card+(T.card:ℝ))) := by
  let f (r : G) := ‖cross B C r‖
  let g (r : G) := ‖cross D T r‖
  have ht : ‖∑ t ∈ T, omitted A B C D R t‖ ≤ s * ∑ r : G, f r * g r := by
    rw [add_omitted,mul_sum]
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R) ?_)
    · refine sum_le_sum (fun r hr => ?_)
      rw [summands]
      exact mul_le_mul_of_nonneg_right (small r hr) (by positivity)
    · intro r _ _
      unfold f g
      positivity
  calc
    _ ≤ (s * ∑ r : G, f r * g r)^2 := pow_le_pow_left₀ (norm_nonneg _) ht _
    _ = s^2 * (∑ r : G, f r * g r)^2 := mul_pow _ _ _
    _ ≤ s^2 * ((∑ r : G, (f r)^2) * ∑ r : G, (g r)^2) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ f g) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (s^2) ((N:ℝ)*C.card*(B.card+(C.card:ℝ)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mixed hB C) (mixed hD T) (by positivity) (by positivity)) (by positivity)


def high (A : Finset G) (s : ℝ) : Finset G := univ.filter fun r => s < ‖coeff A r‖

def predict (A B C D : Finset G) (s : ℝ) (t : G) : ℝ :=
  (omitted A B C D (high A s) t).re

lemma high_size {A : Finset G} (hA : Thin A) {s : ℝ} (hs : 0 ≤ s) :
    ((high A s).card:ℝ)*s^4 ≤ (N:ℝ)*A.card*(A.card+(A.card:ℝ)) := by
  calc
    _ = ∑ _ ∈ high A s, s^4 := by simp
    _ ≤ ∑ r ∈ high A s, ‖cross A A r‖ ^ 2 := by
      refine sum_le_sum fun r hr => ?_
      rw [abs_cross,← sq,← pow_mul]
      exact pow_le_pow_left₀ hs (mem_filter.mp hr).2.le _
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sq_nonneg _)).trans (mixed hA A)

lemma total_error (A B C D : Finset G) (s : ℝ) (t : G) :
    (N:ℝ)*hits A B C D t - predict A B C D s t =
      (omitted A B C D (high A s)ᶜ t).re := by
  have H : omitted A B C D (high A s) t + omitted A B C D (high A s)ᶜ t =
      (N:ℂ)*hits A B C D t := by
    unfold omitted
    rw [sum_add_sum_compl,count_four]
  have H' := congrArg Complex.re H
  simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at H'
  unfold predict
  linarith

/-- All shifts on which the prediction exceeds the true count by at
least u. The estimate is one-sided, which is enough to force collisions. -/
theorem exceptions {A B C D : Finset G} (T : Finset G)
    (hB : Thin B) (hD : Thin D) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (bad : ∀ t ∈ T, (N:ℝ)*hits A B C D t + u ≤ predict A B C D s t) :
    (T.card:ℝ)*u^2 ≤ s^2 * ((N:ℝ)*C.card*(B.card+(C.card:ℝ))) *
      ((N:ℝ)*(D.card+(T.card:ℝ))) := by
  by_cases emp : T = ∅
  · rw [emp,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have tp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  let R := (high A s)ᶜ
  have h1 : (T.card:ℝ)*u ≤ ‖∑ t ∈ T, omitted A B C D R t‖ := by
    calc
      _ = ∑ _ ∈ T, u := by simp
      _ ≤ ∑ t ∈ T, -(omitted A B C D R t).re := by
        refine sum_le_sum fun t ht => ?_
        unfold R
        rw [← total_error]
        linarith [bad t ht]
      _ ≤ _ := by
        rw [sum_neg_distrib,← Complex.re_sum]
        exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
  have h2 := tail_square (A:=A) (C:=C) T R hB hD hs (fun r hr =>
    le_of_not_gt (fun he => mem_compl.mp hr (mem_filter.mpr ⟨mem_univ _,he⟩)))
  apply le_of_mul_le_mul_left _ tp
  convert (pow_le_pow_left₀ (mul_nonneg tp.le hu) h1 2).trans h2 using 1 <;> ring

end Echo357

