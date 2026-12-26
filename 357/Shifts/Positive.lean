import Correlation

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

private def realTrace (f : G → ℝ) (r : G) : ℝ :=
  ∑ x : G, f x * (ZMod.stdAddChar (x*r)).re

private lemma realTrace_zero (f : G → ℝ) : realTrace f 0 = ∑ x : G, f x := by
  simp [realTrace]

private lemma realTrace_mul {b h : G → ℝ}
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    (f : G → ℝ) (u : G) :
    realTrace (fun x => h x * f x) u = ∑ r : G, b r * realTrace f (r+u) := by
  have e (x : G) :
      h x * (ZMod.stdAddChar (x*u)).re =
        ∑ r : G, b r * (ZMod.stdAddChar (x*(r+u))).re := by
    have a : (h x : ℂ) * ZMod.stdAddChar (x*u) =
        ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (x*(r+u)) := by
      rw [reprh, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ←AddChar.map_add_eq_mul, mul_comm r x, mul_add]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum] using congrArg Complex.re a
  unfold realTrace
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun r x =>
    b r * (f x * (ZMod.stdAddChar (x*(r+u))).re))]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm (h x), mul_assoc, e, mul_sum]
  exact sum_congr rfl fun r _ => by ring

private lemma realTrace_pow {b h : G → ℝ}
    (hb : ∀ r, 0 ≤ b r)
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    (k : ℕ) (u : G) : 0 ≤ realTrace (fun x => h x ^ k) u := by
  induction k generalizing u with
  | zero =>
    simp only [realTrace, pow_zero, one_mul, ←Complex.re_sum,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
    split <;> simp
  | succ k ih =>
    simp only [pow_succ']
    rw [realTrace_mul reprh]
    exact sum_nonneg fun r _ => mul_nonneg (hb r) (ih (r+u))

theorem positive_odd {b h : G → ℝ}
    (hb : ∀ r, 0 ≤ b r)
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    (j : ℕ) : 0 ≤ ∑ x : G, h x^(2*j+1) := by
  rw [←realTrace_zero]
  exact realTrace_pow hb reprh _ _

private lemma correlation_kernel (A : Finset G) (x : G) :
    (((N:ℝ) * rep A (-x) : ℝ) : ℂ) =
      ∑ r : G, ((‖coeff A r‖^2 : ℝ) : ℂ)*ZMod.stdAddChar (r*x) := by
  have e (r : G) : ((‖coeff A r‖^2 : ℝ) : ℂ) = cross A A r := by
    rw [cross, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e,expand,sum_mul,←AddChar.map_add_eq_mul,←mul_add]
  rw [sum_comm]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card, rep,
    card_filter, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [←eq_neg_iff_add_eq_zero]

#print axioms positive_odd

private lemma test_trace {b h : G → ℝ}
    (hb : ∀ r, 0 ≤ b r)
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (u : G) :
    0 ≤ realTrace (fun x => (h x^(j+1)+a*h x^j)^2) u := by
  have t := add_nonneg (add_nonneg
    (realTrace_pow hb reprh (j+1+(j+1)) u)
    (mul_nonneg (show 0 ≤ 2*a by positivity) (realTrace_pow hb reprh (j+1+j) u)))
    (mul_nonneg (sq_nonneg a) (realTrace_pow hb reprh (j+j) u))
  apply t.trans
  unfold realTrace
  simp only [mul_sum, ←sum_add_distrib]
  exact sum_le_sum fun x _ => by simp only [pow_add]; exact le_of_eq (by ring)

/-- Comparison with the complete Fourier weight of a thin set.
This only needs nonnegative real Fourier traces of the test function,
together with its pointwise nonnegativity. -/
private lemma positive_comparison {A : Finset G} {n : ℝ}
    (thin : Thin A) (hn : 0 < n) (sz : (A.card:ℝ) ≤ n)
    {b h : G → ℝ} (cap : ∀ r, b r ≤ ‖coeff A r‖^2/n^2)
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    (P : G → ℝ) (pos : ∀ x, 0 ≤ P x) (pd : ∀ u, 0 ≤ realTrace P u) :
    (∑ x : G, h x * P x) ≤ (N:ℝ)/n^2*(∑ x : G, P x) + (N:ℝ)/n*P 0 := by
  have compare : (∑ x : G, h x * P x) * n^2 ≤
      ∑ x : G, ((N:ℝ)*rep A (-x)) * P x := by
    have k := realTrace_mul (b:=fun r => ‖coeff A r‖^2)
      (h:=fun x => (N:ℝ)*rep A (-x)) (correlation_kernel A) P 0
    have q := realTrace_mul reprh P 0
    rw [realTrace_zero] at q k
    rw [q,k,sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < n^2)).mp
      (cap r)) (pd _)
  have estimate :
      (∑ x : G, ((N:ℝ)*rep A (-x)) * P x) ≤
      (N:ℝ)*(∑ x : G, P x)+(N:ℝ)*n*P 0 := by
    calc
      _ ≤ ∑ x : G, ((N:ℝ) * P x + if x=0 then (N:ℝ)*n*P 0 else 0) := by
        refine sum_le_sum fun x _ => ?_
        by_cases ex : x=0
        · rw [if_pos ex,ex,neg_zero,rep_zero]
          have d := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg N)) (pos 0)
          exact d.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (pos 0)))
        · rw [if_neg ex,add_zero]
          have t : (rep A (-x):ℝ) ≤ 1 := by
            exact_mod_cast one_rep thin (neg_ne_zero.mpr ex)
          have d := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg N)
          rw [mul_one] at d
          exact mul_le_mul_of_nonneg_right d (pos x)
      _ = _ := by rw [sum_add_distrib, ←mul_sum]; simp
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  apply (compare.trans estimate).trans
  rw [add_mul, mul_right_comm ((N:ℝ)/n^2), div_mul_cancel₀ _ (by positivity : n^2 ≠ 0),
    mul_right_comm ((N:ℝ)/n), show (N:ℝ)/n*n^2=(N:ℝ)*n by
      rw [sq, ←mul_assoc,div_mul_cancel₀ _ hn.ne']]

/-- A polynomial test with nonnegative coefficients and nonnegative values. -/
theorem positive_test {A : Finset G} {n : ℝ}
    (thin : Thin A) (hn : 0 < n) (sz : (A.card:ℝ) ≤ n)
    {b h : G → ℝ} (hb : ∀ r, 0 ≤ b r) (cap : ∀ r, b r ≤ ‖coeff A r‖^2/n^2)
    (reprh : ∀ x, (h x : ℂ) = ∑ r : G, (b r : ℂ)*ZMod.stdAddChar (r*x))
    {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (∑ x : G, h x * (h x^(j+1)+a*h x^j)^2) ≤
      (N:ℝ)/n^2*(∑ x : G, (h x^(j+1)+a*h x^j)^2) +
      (N:ℝ)/n*(h 0^(j+1)+a*h 0^j)^2 :=
  positive_comparison thin hn sz cap reprh (fun x => (h x^(j+1)+a*h x^j)^2)
    (fun _ => sq_nonneg _) (test_trace hb reprh ha j)

#print axioms positive_test

end Echo357
