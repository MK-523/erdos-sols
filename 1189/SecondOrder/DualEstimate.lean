import DualPrime

/-!
# Uniform shift of an integrated prime asymptotic

For m = log u, the sole analytic input to this step is the two-term estimate
  |(2m)^3 P(u) - (2m)^2 - 3(2m)| ≤ K,   m ≥ 1.
We evaluate at m = 1/(2d) + δ. Near the reference logarithm the error has
quadratic dependence on δ. For small u, use P(u) ∈ [0,1] and a cubic moment.
-/
noncomputable section
namespace E1189.Dual
set_option maxHeartbeats 2000000

theorem near_poly {E w K t : ℝ} (hk : 0 ≤ K) (hE : |E| ≤ K) (hw : 1/2 ≤ w) :
    |E + 4*w^2*t^2 - 6*w*(w+1)*t| ≤ w^3 * ((8*K+44)*(1+t^2)) := by
  have hw₀ : 0 ≤ w := by linarith
  have h₁ : w^2 ≤ 2*w^3 := by
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg w)]
  have h₂ : w ≤ 4*w^3 := by
    linarith only [mul_le_mul_of_nonneg_right hw hw₀,h₁]
  have h₃ : 1 ≤ 8*w^3 := by linarith only [hw,h₂]
  have h₄ : w*(w+1) ≤ 6*w^3 := by linarith only [h₁,h₂]
  have h₅ : |t| ≤ 1+t^2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (t-1),sq_nonneg (t+1),sq_nonneg t]
  have h₆ : |6*w*(w+1)*t| ≤ 36*w^3*(1+t^2) := by
    have b : 0 ≤ 6*w*(w+1) := mul_nonneg (mul_nonneg (by norm_num) hw₀)
      (add_nonneg hw₀ zero_le_one)
    rw [abs_mul,abs_of_nonneg b]
    exact mul_le_mul (by linarith only [h₄]) h₅ (abs_nonneg _)
      (by linarith only [h₃])
  have h₇ : |4*w^2*t^2| ≤ 8*w^3*t^2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg w)) (sq_nonneg t))]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (sq_nonneg t)
  have h₈ := mul_le_mul_of_nonneg_right h₃ hk
  have h₉ := mul_nonneg (mul_nonneg (pow_nonneg hw₀ 3) hk) (sq_nonneg t)
  have ha := abs_sub (E+4*w^2*t^2) (6*w*(w+1)*t)
  have hb := abs_add_le E (4*w^2*t^2)
  linarith only [ha,hb,hE,h₃,h₆,h₇,h₈,h₉]

theorem near {P m d K t : ℝ} (hk : 0 ≤ K) (hd : 0 < d)
    (hm : 2*d*m = 1+2*d*t) (hlo : 1/2 ≤ 2*d*m)
    (hp : |(2*m)^3*P - (2*m)^2 - 3*(2*m)| ≤ K) :
    |P/d - (1+3*d-2*d*t)| ≤ d^2*((8*K+44)*(1+t^2)) := by
  let w := 2*d*m
  let E := (2*m)^3*P - (2*m)^2 - 3*(2*m)
  have hw : 1/2 ≤ w := hlo
  have hpw : 0 < w := by linarith
  have he : w^3 * (P/d - (1+3*d-2*d*t)) =
      d^2 * (E + 4*w^2*t^2 - 6*w*(w+1)*t) := by
    have eq : w^3 * (P/d) = d^2 * ((2*m)^3*P) := by
      unfold w
      field_simp
    have eq₂ : E*d^2 = d^2 * ((2*m)^3*P) - w^2 - 3*d*w := by
      unfold w E
      ring
    rw [mul_sub,eq,mul_sub (d^2),mul_add (d^2),mul_comm _ E,eq₂]
    rw [show w = 1+2*d*t from hm]
    ring
  apply le_of_mul_le_mul_left _ (pow_pos hpw 3)
  rw [← abs_of_pos (pow_pos hpw 3),← abs_mul,abs_of_pos (pow_pos hpw 3),he,
    abs_mul,abs_of_nonneg (sq_nonneg d)]
  exact (mul_le_mul_of_nonneg_left (near_poly (t:=t) hk hp hw) (sq_nonneg d)).trans_eq
    (by ring)


theorem far_poly {x : ℝ} (hx : 1/8 ≤ x) : 6+2*x ≤ 3200*x^3 := by
  have h₁ : 1/512 ≤ x^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hx 3]
  have h₂ : x ≤ 64*x^3 := by
    have hx' : 0 ≤ x := by linarith only [hx]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 2) hx']
  linarith only [h₁,h₂]

theorem far {P d t l T : ℝ} (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (ht : |t-l| ≤ T) (hT : d*T ≤ 1/8)
    (hlo : 1+2*d*t ≤ 1/2) :
    |P/d - (1+3*d-2*d*t)| ≤ 3200*d^2*|l|^3 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hd.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hd.le
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs l) hd.le
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self l) hd.le
  have h₅ : 1/8 ≤ d*|l| := by linarith only [hlo,h₁,hT,h₃]
  have h₆ := far_poly h₅
  have h₇ : |d*(1+3*d-2*d*t)| ≤ 5+2*(d*|l|) := by
    have h₈ : |1+3*d-2*d*t| ≤ 5+2*(d*|l|) := by
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂,h₃,h₄,hT,hd,hd']
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd').trans h₈
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne']
  have h₈ := abs_sub P (d*(1+3*d-2*d*t))
  rw [abs_of_nonneg hp] at h₈
  linarith only [h₈,h₇,h₆,hp']


theorem shift_bound {T t l : ℝ} (hT : 1 ≤ T) (ht : |t-l| ≤ T) :
    1+t^2 ≤ 5*T^2*(1+|l|^3) := by
  have h₁ : 1 ≤ T^2 := by linarith only [pow_le_pow_left₀ zero_le_one hT 2]
  have h₂ : (t-l)^2 ≤ T^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₃ : l^2 ≤ 1+|l|^3 := by
    have h₄ := mul_nonneg (sq_nonneg (|l|-1)) (add_nonneg (abs_nonneg l) zero_le_one)
    have h₅ : 0 ≤ |l| := abs_nonneg _
    rw [← sq_abs l]
    linarith only [h₄,h₅]
  have h₆ := mul_le_mul_of_nonneg_right h₁ (pow_nonneg (abs_nonneg l) 3)
  linarith only [h₁,h₂,h₃,h₆,sq_nonneg (t-2*l),pow_nonneg (abs_nonneg l) 3]

def errorFactor (K : ℝ) : ℝ := 3200 + 5*(8*K+44)

theorem uniform {P m d K t l T : ℝ} (hk : 0 ≤ K) (hd : 0 < d) (hd' : d ≤ 1/24)
    (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hpnt : 1 ≤ m → |(2*m)^3*P - (2*m)^2 - 3*(2*m)| ≤ K)
    (hm : 2*d*m = 1+2*d*t)
    (ht : |t-l| ≤ T) (hT : 1 ≤ T) (hT' : d*T ≤ 1/8) :
    |P/d - (1+3*d-2*d*t)| ≤ errorFactor K * (d*T)^2 * (1+|l|^3) := by
  have h₁ : 1 ≤ T^2 := by linarith only [pow_le_pow_left₀ zero_le_one hT 2]
  have h₂ : 0 ≤ |l|^3 := pow_nonneg (abs_nonneg _) _
  have h₃ : 0 ≤ 8*K+44 := by linarith only [hk]
  have h₄ := mul_nonneg (sq_nonneg (d*T)) (add_nonneg zero_le_one h₂)
  unfold errorFactor
  rcases le_total (1/2) (2*d*m) with h | h
  · have hm' : 1 ≤ m := by
      apply le_of_mul_le_mul_left _ hd
      linarith only [h,hd']
    have hv := near (t:=t) hk hd hm h (hpnt hm')
    have hu := mul_le_mul_of_nonneg_left (shift_bound hT ht) (mul_nonneg (sq_nonneg d) h₃)
    linarith only [hu,hv,h₄]
  · have hv := far hp hp' hd (by linarith only [hd']) ht hT' (by linarith only [hm,h])
    have hu := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg d) h₂)
    linarith only [hu,hv,sq_nonneg (d*T),mul_nonneg h₃ h₄]

#print axioms uniform
end E1189.Dual

