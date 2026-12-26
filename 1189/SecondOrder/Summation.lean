import Moments

/-! Summing the uniform approximation for the costs r ≥ n t.
Monotonicity and the approximation at n control the remaining rows. -/
noncomputable section
namespace E1189.Moments
open Finset
set_option maxHeartbeats 1000000
variable {s l F : ℕ → ℝ} {n : ℕ} {b d a t E : ℝ}

theorem early_card (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((range n).filter fun i : ℕ => ((i:ℝ)+1) < n*t).card : ℝ) ≤ (n:ℝ)*t := by
  let S := (range n).filter fun i : ℕ => ((i:ℝ)+1) < n*t
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ht
  let m := S.max' h
  have hm := (mem_filter.mp (S.max'_mem h)).2
  have hh : S ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
  have hc := card_le_card hh
  rw [card_range] at hc
  have u : (S.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hc
  exact u.trans hm.le

theorem mono_s (h : Data s l) : Monotone s := by
  intro i j hij
  have u : (i:ℝ) ≤ j := by exact_mod_cast hij
  rw [← h.sq,← h.sq] at u
  nlinarith [h.nn j]

theorem row_bounded (h : Data s l) (hb : -1 ≤ b) (hb' : b ≤ 1)
    (hd : 0 ≤ d) (hdl : d*l n ≤ 1) {r : ℕ} (hr : r ≤ n) :
    0 ≤ row s l b d (l n) r ∧ row s l b d (l n) r ≤ s n*4 := by
  have q := mul_nonneg hd (sub_nonneg.mpr (h.mono hr))
  have v : 0 ≤ 2+b+d*(l n-l r) := by linarith
  have w : 2+b+d*(l n-l r) ≤ 4 := by linarith only [hb',hdl,mul_nonneg hd (h.sign r)]
  exact ⟨mul_nonneg (h.nn _) v,mul_le_mul (mono_s h hr) w v (h.nn _)⟩

def Fits (s l F : ℕ → ℝ) (n : ℕ) (a b d t E : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n → n*t ≤ (r:ℝ) →
    |F r - a*row s l b d (l n) r| ≤ a*s r*E

theorem bulk (h : Data s l) (hf : Monotone F) (hp : ∀ i, 0 ≤ F i)
    (hb : -1 ≤ b) (hb' : b ≤ 1) (hd : 0 ≤ d) (hdl : d*l n ≤ 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) (hE : 0 ≤ E)
    (hn : 1 ≤ n) (hbnd : Fits s l F n a b d t E) :
    |(∑ i ∈ range n, F (i+1)) - a*(∑ i ∈ range n, row s l b d (l n) (i+1))| ≤
      n * (a*s n)*(E+4*t) := by
  have w := mul_nonneg ha (h.nn n)
  have he := hbnd n hn le_rfl (by simpa using mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) n))
  have v := (abs_le.mp he).2
  have u := mul_le_mul_of_nonneg_left (row_bounded h hb hb' hd hdl le_rfl).2 ha
  have all : ∀ i ∈ range n, |F (i+1)-a*row s l b d (l n) (i+1)| ≤
      a*s n*E + if ((i:ℝ)+1) < n*t then a*s n*4 else 0 := by
    intro i hi
    have hh : i+1 ≤ n := mem_range.mp hi
    split
    · obtain ⟨q,p⟩ := row_bounded h hb hb' hd hdl hh
      apply abs_le.mpr
      constructor
      · linarith only [hp (i+1),mul_le_mul_of_nonneg_left p ha,mul_nonneg w hE]
      · linarith only [hf hh,v,u,mul_nonneg ha q]
    · rename_i hn'
      rw [add_zero]
      exact (hbnd _ (Nat.succ_pos i) hh (by rw [Nat.cast_succ]; exact le_of_not_gt hn')).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mono_s h hh) ha) hE)
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum all).trans ?_)
  rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (early_card n ht) (show 0 ≤ a*s n*4 by positivity)]

theorem sum_estimate (h : Data s l) (hf : Monotone F) (hp : ∀ i, 0 ≤ F i)
    (hb : -1 ≤ b) (hb' : b ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (hdl : d*l n ≤ 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) (hE : 0 ≤ E)
    (hn : 1 ≤ n) (hbnd : Fits s l F n a b d t E) :
    |(∑ i ∈ range n, F (i+1)) - (4/3)*a*n*s n*(1+b/2+d/3)| ≤
      n * (a*s n)*(E+4*t) + a*(n*(6+l n)) := by
  have m := sum_bound h hb hb' hd hd' n
  have q := bulk h hf hp hb hb' hd hdl ha ht ht' hE hn hbnd
  have mm := mul_le_mul_of_nonneg_left m ha
  conv_lhs at mm => lhs; rw [← abs_of_nonneg ha]
  rw [← abs_mul, mul_sub] at mm
  have t1 := abs_sub_le (∑ i ∈ range n, F (i+1))
    (a*(∑ i ∈ range n, row s l b d (l n) (i+1))) (a*(2/3*s n^3*(2+b+2*d/3)))
  have te : a*(2/3*s n^3*(2+b+2*d/3)) = (4/3)*a*n*s n*(1+b/2+d/3) := by
    rw [pow_succ,h.sq]
    ring
  have z := t1.trans (add_le_add q mm)
  rwa [te] at z

end E1189.Moments
