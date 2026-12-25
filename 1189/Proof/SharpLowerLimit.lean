import SharpLowerBase
import WideResult
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Transfer of the arithmetic estimates to real ratios. -/
namespace E1189.FactorialSieve
open Finset Filter

theorem cut_iff {a : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n →
      (harmonicBlock n : ℝ) < a ∧ a ≤ (harmonicBlock n : ℝ) + 1/(2*(n:ℝ))) (x : ℚ) :
    belowLogTwo x ↔ (x : ℝ) < a := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact (show (x:ℝ) < (harmonicBlock n : ℝ) by exact_mod_cast h).trans (ha n hn).1
  · intro h
    have hp := sub_pos.mpr h
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / (a - (x:ℝ)))
    have pn : (0:ℝ) < n := (by positivity : (0:ℝ) < 1 / (a - (x:ℝ))).trans hn
    have p : 1 ≤ n := Nat.cast_pos.mp pn
    have err : 1 / (2 * (n:ℝ)) < a - (x:ℝ) := by
      exact (one_div_lt (by positivity) hp).mpr (by linarith)
    refine ⟨n,p,?_⟩
    have lhs := (ha n p).2
    have ht : (x:ℝ) < (harmonicBlock n : ℝ) := by linarith only [err,lhs]
    exact_mod_cast ht

theorem real_ratio_of_cut {a : ℝ} (ha : a < 1) 
    (hs : ∀ x : ℚ, belowLogTwo x ↔ (x : ℝ) < a)
    {c : ℝ} (hc : c < 1 / (1 - a)) :
    ∀ᶠ k : ℕ in atTop, c * ((k:ℝ)+4) < (leastModulus k:ℝ) := by
  have h₁ := sub_pos.mpr ha
  have h₂ : max c 0 < 1 / (1 - a) := max_lt hc (by positivity)
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn h₂
  obtain ⟨ltq,pos⟩ := max_lt_iff.mp hq
  have qr : 0 < q := by exact_mod_cast pos
  have tq : 1 - 1 / (q:ℝ) < a := by
    have h₃ := (lt_one_div pos h₁).mp hqa
    linarith only [h₃]
  have qt : belowLogTwo (1-1/q) := by
    apply (hs _).mpr
    push_cast
    exact tq
  obtain ⟨K,hK⟩ := eventual_ratio qr qt
  apply eventually_atTop.2
  refine ⟨K,fun k hk => ?_⟩
  have bound : (q:ℝ)*((k:ℝ)+4) ≤ (leastModulus k:ℝ) := by exact_mod_cast hK k hk
  exact (mul_lt_mul_of_pos_right ltq (by positivity)).trans_le bound

theorem ratio_upper :
    ∀ᶠ k : ℕ in atTop, (leastModulus k : ℝ) / (k:ℝ) ≤ 14 := by
  obtain ⟨K,hK⟩ := Wide.simultaneous
  apply eventually_atTop.2
  refine ⟨K+1,fun k hk => ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr
  exact_mod_cast (hK k (by omega)).minimum

theorem liminf_of_bound {b : ℝ}
    (h : ∀ c < b, ∀ᶠ k : ℕ in atTop, c * ((k:ℝ)+4) < (leastModulus k:ℝ)) :
    b ≤ liminf (fun k : ℕ => (leastModulus k : ℝ) / (k:ℝ)) atTop := by
  have up := isBoundedUnder_of_eventually_le ratio_upper
  apply le_of_forall_lt
  intro c hc
  obtain ⟨d,hcd,hdb⟩ := exists_between hc
  apply hcd.trans_le
  apply le_liminf_of_le up.isCoboundedUnder_flip
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h d hdb)
  apply eventually_atTop.mpr
  refine ⟨K+1,fun k hk => ?_⟩
  by_cases hd : 0 ≤ d
  · apply (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr
    exact (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ) ≤ (k:ℝ)+4) hd).trans
      (hK k (by omega)).le
  · exact (le_of_not_ge hd).trans (by positivity)

end E1189.FactorialSieve
