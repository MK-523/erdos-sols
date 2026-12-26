import Compare
import Small
import Factorial
import Middle
open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3000000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem power_band {A X S : Finset G} {n e y K : ℝ} {k : ℕ}
    (ta : Thin A) (tx : Thin X) (np : 0 < n) (yp : 0 < y)
    (an : (A.card:ℝ) ≤ n) (xn : (X.card:ℝ) ≤ n)
    (eq : K = (N:ℝ)/n^2) (kp : 1 ≤ K) (ep : 0 < e) (es : e ≤ 1)
    (l : 128*K ≤ k*e) (u : (k:ℝ)*e ≤ 129*K)
    (diag : (k:ℝ)*(2*K/y^2+2*K)^(2*k) ≤ n)
    (sym : ∀ r, -r ∈ S ↔ r ∈ S)
    (cut : ∀ r ∈ S, y*n ≤ ‖coeff A r‖)
    (lim : ∀ r ∈ S, ‖coeff X r‖ ≤ e*n/16) :
    (∑ r ∈ S, (‖coeff X r‖^2/n^2)^2) ≤ e*K/4 := by
  let b := fun r => if r ∈ S then ‖coeff X r‖^2/n^2 else 0
  have hb (r) : 0 ≤ b r := by unfold b; split_ifs <;> positivity
  have ev (r) : b (-r) = b r := by simp only [b,sym,norm_neg_freq]
  have cap (r) : b r ≤ ‖coeff X r‖^2/n^2 := by unfold b; split_ifs <;> first | exact le_rfl | positivity
  have upper (r) : b r ≤ (e/16)^2 := by
    unfold b
    split_ifs with h
    · rw [div_le_iff₀ (by positivity)]
      have t := pow_le_pow_left₀ (norm_nonneg _) (lim _ h) 2
      linarith only [t]
    · positivity
  have sum1 : (∑ r, b r) ≤ 2*K/y^2 := by
    simp only [b,← sum_filter,filter_mem_eq_inter,univ_inter,eq]
    exact small_total ta tx np yp an xn cut
  have sum2 : (∑ r, b r^2) = ∑ r ∈ S, (‖coeff X r‖^2/n^2)^2 := by
    simp only [b,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← sum2]
  by_contra! bad
  have small (r : G) : k*b r^2 ≤ (∑ z, b z^2)/2 :=
    (atom kp ep es u (hb r) (upper r)).trans (by linarith only [bad])
  have diag' : (k:ℝ)*((∑ r, b r)+2*K)^(2*k) ≤ n := by
    have kn : 0 ≤ K := by linarith
    have nn : 0 ≤ ∑ r, b r := sum_nonneg fun r _ => hb r
    apply le_trans _ diag
    gcongr
  have m := compare_moments tx np xn eq kp hb ev cap small diag'
  apply (factorial_gap kp ep es l u).not_ge
  have kn : 0 ≤ K := by linarith
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ e*K/8 by positivity) (by linarith only [bad]) k)
    (Nat.cast_nonneg _)).trans m

lemma mid_sym (A B C D : Finset G) (n e y : ℝ) (r : G) :
    -r ∈ midSet A B C D n e y ↔ r ∈ midSet A B C D n e y := by
  simp [midSet,bigSet,high,norm_neg_freq]

lemma mid_lim {A B C D : Finset G} {n e y : ℝ} {X : Finset G}
    (h : X ∈ [A,B,C,D]) (r : G) (hr : r ∈ midSet A B C D n e y) :
    ‖coeff X r‖ ≤ e*n/16 := by
  simp only [midSet,bigSet,high,mem_sdiff,mem_union,mem_filter,mem_univ,true_and,
    not_or,not_lt] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> tauto

#print axioms power_band
end Echo357
