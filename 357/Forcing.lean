import Correlation

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 4400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def mass (C : Finset G) (s : ℝ) := ∑ r ∈ high C s, ‖coeff C r‖^2

lemma unit_phase (a : G) : ‖ZMod.stdAddChar a‖ = 1 := by
  simp

lemma coeff_bound (A : Finset G) (r : G) : ‖coeff A r‖ ≤ (A.card:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp

lemma cross_phases (A B C : Finset G) (t r : G) :
    signal C A C B r * conj (ZMod.stdAddChar (r*t)) =
      (↑(‖coeff C r‖^2) : ℂ) *
      ∑ y ∈ B, ∑ x ∈ A, ZMod.stdAddChar (r*(y-x-t)) := by
  have he : (↑(‖coeff C r‖^2) : ℂ) = coeff C r * conj (coeff C r) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,show (∑ y ∈ B, ∑ x ∈ A, ZMod.stdAddChar (r*(y-x-t))) =
    cross B A r * conj (ZMod.stdAddChar (r*t)) by
      rw [expand,sum_product]
      simp only [sum_mul,mul_sub]
      simp only [sub_eq_add_neg,flip,AddChar.map_add_eq_mul]]
  simp only [signal,cross,map_mul,starRingEnd_self_apply]
  ring

lemma near_re (r a b s t : G)
    (h : ‖ZMod.stdAddChar (r*a)-ZMod.stdAddChar (r*s)‖ ≤ 1/4)
    (g : ‖ZMod.stdAddChar (r*b)-ZMod.stdAddChar (r*t)‖ ≤ 1/4) :
    1/2 ≤ (ZMod.stdAddChar (r*(b-a-(t-s)))).re := by
  have e (x y : G) : ‖ZMod.stdAddChar (r*(x-y)) - 1‖ =
      ‖ZMod.stdAddChar (r*x)-ZMod.stdAddChar (r*y)‖ := by
    rw [← mul_one ‖_ - (1:ℂ)‖,← unit_phase (r*y),← norm_mul,
      sub_mul,one_mul,← AddChar.map_add_eq_mul,← mul_add,sub_add_cancel]
  have z := dist_triangle (ZMod.stdAddChar (r*(b-t))) 1 (ZMod.stdAddChar (r*(a-s)))
  simp only [dist_eq_norm] at z
  rw [norm_sub_rev 1, e, e] at z
  have he : ‖ZMod.stdAddChar (r*(b-a-(t-s)))-1‖ ≤ 1/2 := by
    rw [show b-a-(t-s)=b-t-(a-s) by ring,e]
    linarith
  have p := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.one_re] at p
  linarith [(abs_le.mp p).1]


lemma phase_gain (A B C : Finset G) (s t r : G)
    (ha : ∀ a ∈ A, ‖ZMod.stdAddChar (r*a)-ZMod.stdAddChar (r*s)‖ ≤ 1/4)
    (hb : ∀ b ∈ B, ‖ZMod.stdAddChar (r*b)-ZMod.stdAddChar (r*t)‖ ≤ 1/4) :
    ‖coeff C r‖^2 * (B.card * (A.card:ℝ)/2) ≤
      (signal C A C B r * conj (ZMod.stdAddChar (r*(t-s)))).re := by
  rw [cross_phases,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ = ∑ _ ∈ B, ∑ _ ∈ A, (1:ℝ)/2 := by simp;ring
    _ ≤ _ := by
      refine sum_le_sum fun b h => ?_
      rw [Complex.re_sum]
      exact sum_le_sum fun a g => near_re r a b s t (ha a g) (hb b h)

lemma phase_loss (A B C : Finset G) (d r : G) :
    -(‖coeff C r‖^2 * (B.card * (A.card:ℝ))) ≤
      (signal C A C B r * conj (ZMod.stdAddChar (r*d))).re := by
  rw [neg_le]
  apply (neg_le_abs _).trans
  apply (Complex.abs_re_le_norm _).trans
  simp [signal,abs_cross]
  calc
    _ = ‖coeff C r‖^2 * (‖coeff B r‖ * ‖coeff A r‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (coeff_bound B r) (coeff_bound A r)
      (norm_nonneg _) (by positivity)) (sq_nonneg _)


lemma zero_mass (C : Finset G) {x : ℝ} (hx : x < C.card) :
    (C.card:ℝ)^2 ≤ mass C x := by
  have he : ‖coeff C 0‖ = (C.card:ℝ) := by simp [coeff]
  have h : (0:G) ∈ high C x := mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩
  exact (congrArg (· ^ 2) he.symm).le.trans
    (single_le_sum (f:=fun r => ‖coeff C r‖^2) (fun _ _ => sq_nonneg _) h)

lemma predict_gain (A B C : Finset G) (s t : G) {x y : ℝ}
    (hx : x < C.card) (hy : y ≤ x)
    (gap : mass C y - mass C x ≤ (C.card:ℝ)^2 / 4)
    (ha : ∀ a ∈ A, ∀ r ∈ high C x, ‖ZMod.stdAddChar (r*a)-ZMod.stdAddChar (r*s)‖ ≤ 1/4)
    (hb : ∀ b ∈ B, ∀ r ∈ high C x, ‖ZMod.stdAddChar (r*b)-ZMod.stdAddChar (r*t)‖ ≤ 1/4) :
    (C.card:ℝ)^2 * (B.card * (A.card:ℝ))/4 ≤ predict C A C B y (t-s) := by
  let l (r : G) := (signal C A C B r * conj (ZMod.stdAddChar (r*(t-s)))).re
  have sub : high C x ⊆ high C y := fun _ hr =>
    mem_filter.mpr ⟨mem_univ _,hy.trans_lt (mem_filter.mp hr).2⟩
  have h : mass C x * (B.card * (A.card:ℝ)/2) ≤ ∑ r ∈ high C x, l r := by
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun r hr => phase_gain A B C s t r
      (fun a g => ha a g r hr) (fun b g => hb b g r hr)
  have lo : -((mass C y - mass C x) * (B.card * (A.card:ℝ))) ≤
      ∑ r ∈ high C y \ high C x, l r := by
    unfold mass
    rw [← sum_sdiff_eq_sub sub,sum_mul,← sum_neg_distrib]
    exact sum_le_sum fun r _ => phase_loss A B C _ r
  unfold predict omitted
  rw [Complex.re_sum]
  change _ ≤ ∑ r ∈ high C y, l r
  rw [← sum_sdiff sub]
  have p : 0 ≤ B.card * (A.card:ℝ) := by positivity
  linarith only [lo,h,mul_le_mul_of_nonneg_right gap p,
    mul_le_mul_of_nonneg_right (zero_mass C hx) p]


private lemma tail_numeric {b k m y : ℝ}
    (mb : 0 < b) (bk : b ≤ k) (mp : 0 ≤ m) (yp : 0 ≤ y)
    (small : 16*y*m < k*b^2) :
    y^2*(m*k*(b+k))*(m*(b+b)) < b*(k^2*(b*b)/8)^2 := by
  have kp := mb.trans_le bk
  have sq := pow_lt_pow_left₀ small (by positivity) (by decide : 2 ≠ 0)
  calc
    _ ≤ y^2*(m*k*(k+k))*(m*(b+b)) := by gcongr
    _ = (16*y*m)^2 * (k^2*b/64) := by ring
    _ < (k*b^2)^2 * (k^2*b/64) := mul_lt_mul_of_pos_right sq (by positivity)
    _ = _ := by ring

/-- The forcing step. Endpoint marks lie near the indicated phases and
all the tested shifts are distinct. The conclusion counts real witnesses
in the cyclic group, with no spectral error in the output. -/
theorem force {A B C T : Finset G} (hA : Thin A) (hB : Thin B)
    (a : A.card = T.card) (b : B.card = T.card) (tp : 0 < T.card)
    (size : T.card ≤ C.card)
    {x y : ℝ} (hx : x < C.card) (hy : y ≤ x) (yp : 0 ≤ y)
    (gap : mass C y - mass C x ≤ (C.card:ℝ)^2 / 4)
    (small : 16*y*N < (C.card:ℝ)*T.card^2)
    (ph : ∀ d ∈ T, ∃ s t : G, t-s=d ∧
      (∀ a ∈ A, ∀ r ∈ high C x, ‖ZMod.stdAddChar (r*a)-ZMod.stdAddChar (r*s)‖ ≤ 1/4) ∧
      (∀ b ∈ B, ∀ r ∈ high C x, ‖ZMod.stdAddChar (r*b)-ZMod.stdAddChar (r*t)‖ ≤ 1/4)) :
    ∃ d ∈ T, C.card^2 * T.card^2 < 8*N*hits C A C B d := by
  by_contra! bad
  let u := (C.card:ℝ)^2 * (T.card * (T.card:ℝ))/8
  have h (d : G) (hd : d ∈ T) : (N:ℝ)*hits C A C B d + u ≤ predict C A C B y d := by
    obtain ⟨s,t,rfl,ha,hb⟩ := ph d hd
    have le := predict_gain A B C s t hx hy gap ha hb
    rw [a,b] at le
    have hbad : (8:ℝ)*N*hits C A C B (t-s) ≤ (C.card:ℝ)^2 * (T.card:ℝ)^2 := by
      exact_mod_cast bad _ hd
    unfold u
    linarith
  have z := exceptions T hA hB yp (by unfold u; positivity) h
  rw [a,b] at z
  exact (tail_numeric (by exact_mod_cast tp : 0 < (T.card:ℝ))
    (by exact_mod_cast size : (T.card:ℝ) ≤ C.card) (by positivity) yp small).not_ge z

#print axioms Echo357.count_four
#print axioms Echo357.mixed
#print axioms Echo357.high_size
#print axioms Echo357.exceptions
#print axioms Echo357.force

end Echo357

