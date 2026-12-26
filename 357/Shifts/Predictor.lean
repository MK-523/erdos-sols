import Truncate
import Approx
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 3000000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- A bounded number of modes, determined by A alone, works up to a
quantified exceptional set for each choice of three further thin sets. -/
theorem predictor {A B C D : Finset G} {n L : ℕ} {e : ℝ}
    (hA : Thin A) (hB : Thin B) (hC : Thin C) (hD : Thin D)
    (hn : 0 < n) (hl : 0 < L) (ep : 0 < e)
    (an : A.card ≤ n) (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (ms : N ≤ 5*n^2) (sz : 1024^L*n ≤ N) (budget : 11520 ≤ e^2*L) :
    ((high A (e*n/16)).card:ℝ)*e^4 ≤ 655360 ∧
    ∃ E : Finset G, e^2*L*E.card ≤ 1440*n ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D (e*n/16) t| ≤ e*N*n^2 := by
  have mp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have lp : 0 < (L:ℝ) := by exact_mod_cast hl
  have cap : (N:ℝ) ≤ 5*(n:ℝ)^2 := by exact_mod_cast ms
  have aa : (A.card:ℝ) ≤ n := by exact_mod_cast an
  have dd : (D.card:ℝ) ≤ n := by exact_mod_cast dn
  let x := e*n/16
  let y := √(9*N/(L:ℝ))
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have cut : (L:ℝ)*y^2 = 9*N := by
    unfold y
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ lp.ne']
  have xy : y ≤ x := by
    have h : (L:ℝ)*y^2 ≤ (L:ℝ)*x^2 := by
      unfold x
      linarith only [cut,cap,mul_le_mul_of_nonneg_right budget (sq_nonneg (n:ℝ))]
    have := le_of_mul_le_mul_left h lp
    exact le_of_sq_le_sq this (by unfold x; positivity)
  constructor
  · have h := high_size hA (show 0 ≤ e*n/16 by positivity)
    have r : (N:ℝ)*A.card*(A.card+(A.card:ℝ)) ≤ 5*(n:ℝ)^2*n*(n+(n:ℝ)) := by gcongr
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^4 by positivity)
    linarith only [h,r]
  have szA := (Nat.mul_le_mul_left (1024^L) an).trans sz
  have small := few hA yp szA (by linarith only [cut,mp])
  have sub : 1024^(high A y).card*n ≤ N :=
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) small)).trans sz
  obtain ⟨E,card,hE⟩ := two_tail (A:=A) hB hD np ep yp lp
    (by exact_mod_cast bn) (show (C.card:ℝ) ≤ n by exact_mod_cast cn)
    dd cap cut.le (by linarith only [budget])
  refine ⟨E,card,?_⟩
  intro t ht
  have h1 := hE t ht
  have h2 := truncate (D:=D) hB hC yp xy ((Nat.mul_le_mul_left _ bn).trans sub)
    ((Nat.mul_le_mul_left _ cn).trans sub) t
  have h3 := mul_le_mul_of_nonneg_left dd (show 0 ≤ 8*(N:ℝ)*x by unfold x; positivity)
  have h4 := abs_sub_le ((N:ℝ)*hits A B C D t) (predict A B C D y t) (predict A B C D x t)
  unfold x at *
  linarith only [h1,h2,h3,h4]

#print axioms predictor
end Echo357
