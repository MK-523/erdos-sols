import LcmProfile
import ShortGrowth
import ScaleGrowth

/-! Concentration near a single prime-power profile determined by n.
The radius is O(n^(7/8) log^4 n) without any use of the prime number theorem.
The exceptional fraction is at most 2^(-n) for all sufficiently large n. -/
namespace E1189.Envelope
open Finset Real Filter Topology Layers
noncomputable section
set_option maxHeartbeats 2000000

theorem eventual_critical :
    ∀ᶠ n : ℕ in atTop, critical (n+1) n ≤ 384 * √(n:ℝ) * (log n)^2 := by
  filter_upwards [eventually_ge_atTop 10, Scale.eventual_growth,
    Scale.eventual_absorb 1 64 (by norm_num)] with n hn hg ha
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos_of_pos hn'
  have hx := critical_pos (show 2 ≤ n+1 by omega) n
  have v := critical_bound (show 2 ≤ n+1 by omega) (Nat.le_succ n)
  rw [Nat.cast_succ,add_assoc (n:ℝ),one_add_one_eq_two] at v
  have l := Scale.logs hn
  have hl : 0 < log n := lt_of_lt_of_le zero_lt_one l.1
  have gt : 2 ≤ value (n+1) n := by
    apply le_of_mul_le_mul_right _ hl
    rw [pow_one] at ha
    linarith only [ha,hg]
  have ub : critical (n+1) n * value (n+1) n ≤ 12 * n * log n := by
    linarith only [v,mul_le_mul_of_nonneg_left gt hx.le,
      mul_le_mul_of_nonneg_left l.2.1 hn'.le]
  apply le_of_mul_le_mul_right _ hs
  have h1 := mul_le_mul_of_nonneg_left hg hx.le
  have h2 := mul_le_mul_of_nonneg_right ub hl.le
  calc
    _ ≤ 384 * n * (log n)^2 := by linarith only [h1,h2]
    _ = _ := by
      have e := Real.sq_sqrt hn'.le
      rw [show 384 * √(n:ℝ) * (log n)^2 * √(n:ℝ) =
        384 * (√(n:ℝ))^2 * (log n)^2 by ring,e]

def root8 (n : ℕ) : ℝ := √(√(√(n:ℝ)))

theorem root8_power (n : ℕ) : (root8 n)^4 = √(n:ℝ) := by
  unfold root8
  rw [show 4 = 2*2 by rfl,pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem root8_large {n : ℕ} (hn : 256 ≤ n) : 2 ≤ root8 n := by
  have c : 16 ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  by_contra! small
  have hz : 0 ≤ root8 n := by unfold root8; positivity
  have l := pow_lt_pow_left₀ small hz (by decide : 4 ≠ 0)
  rw [root8_power] at l
  linarith

theorem deficit {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℕ}
    (ht : Short.logCut n ≤ entropy (n+1) h) (hb : entropy (n+1) h ≤ value (n+1) n) :
    value (n+1) n - entropy (n+1) h ≤ 26 * (root8 n)^2 * log n := by
  have gap := Short.cutoff_gap hn (ht.trans hb)
  unfold Short.endpoint at gap
  have ub := mul_le_mul_of_nonneg_right (value_sqrt (n+1) n) (sq_nonneg (log n))
  rw [← root8_power] at ub
  have a := mul_nonneg (show 0 ≤ (root8 n)^4 by positivity) (sq_nonneg (log n))
  have hl := lt_of_lt_of_le zero_lt_one (Scale.logs hn).1
  have c : (value (n+1) n - Short.logCut n)^2 ≤ (26 * (root8 n)^2 * log n)^2 := by
    linarith only [gap,ub,a]
  exact (sub_le_sub_left ht _).trans (le_of_sq_le_sq c (by positivity))

private theorem combine {x l t d u : ℝ} (hx : 0 < x) (hl : 1 ≤ l)
    (ht : t ≤ 2*l) (hu : 2 ≤ u) (ub : x ≤ 384*u^4*l^2)
    (hd : d ≤ 26*u^2*l) :
    (u⁻¹)⁻¹ * (x*d) + (16*u⁻¹*x^2 + 2*x*t) ≤ 3000000*u^7*l^4 := by
  have up : 0 < u := by linarith
  have lp : 0 < l := by linarith
  have a : (u⁻¹)⁻¹ * (x*d) ≤ 9984*u^7*l^4 := by
    rw [inv_inv]
    calc
      _ ≤ u * (x*(26*u^2*l)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd hx.le) up.le
      _ ≤ u * (384*u^4*l^2 * (26*u^2*l)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ub (by positivity)) up.le
      _ = 9984*u^7*l^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by positivity)
  have b : 16*u⁻¹*x^2 ≤ 2359296*u^7*l^4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ub 2)
      (by positivity : 0 ≤ 16*u⁻¹)).trans_eq ?_
    field_simp
    ring
  have c : 2*x*t ≤ 1536*u^7*l^4 := by
    calc
      _ ≤ 2*x*(2*l) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ 2*(384*u^4*l^2)*(2*l) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ub (by norm_num)) (by positivity)
      _ = 1536*u^4*l^3 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide)) (by norm_num))
        (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)
  have z : 0 ≤ u^7*l^4 := by positivity
  linarith only [a,b,c,z]

def profileRadius (n : ℕ) : ℝ := 3000000 * (root8 n)^7 * (log n)^4

theorem concentration :
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ Short.large n (Short.cutoff bank n),
      distance (n+1) (critical (n+1) n) (S.lcm id).factorization ≤ profileRadius n := by
  filter_upwards [eventually_ge_atTop 256, eventual_critical] with n hn hu
  intro S hs
  obtain ⟨irr,eq,_⟩ := familyAt_spec.mp (mem_filter.mp hs).1
  have big : Short.cutoff bank n < (S.lcm id).divisors.card := (mem_filter.mp hs).2
  have hh := lcm_bounded irr
  have hb := lcm_expense irr
  have hV := lcm_entropy irr
  rw [eq] at hh hb hV
  have ht : Short.logCut n ≤ entropy (n+1) (S.lcm id).factorization := by
    rw [hV]
    exact Real.log_le_log (by positivity) (by exact_mod_cast big)
  have he := entropy_upper (show 2 ≤ n+1 by omega) (Nat.le_succ n) _ hh hb
  have d := deficit (show 10 ≤ n by omega) ht he
  have root := root8_large hn
  have rp : 0 < root8 n := by linarith
  have ρ : (root8 n)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) root
  have bd := distance_bound (show 2 ≤ n+1 by omega) (Nat.le_succ n) _ hh hb
    (inv_pos.mpr rp) ρ
  rw [Nat.cast_succ,add_assoc (n:ℝ),one_add_one_eq_two] at bd
  have logs := Scale.logs (show 10 ≤ n by omega)
  rw [← root8_power] at hu
  exact bd.trans (combine (critical_pos (by omega) n) logs.1 logs.2.1 root hu d)

#print axioms concentration

def near (n : ℕ) : Finset (Finset ℕ) :=
  (familyAt n (maxValue n)).filter fun S =>
    distance (n+1) (critical (n+1) n) (S.lcm id).factorization ≤ profileRadius n

theorem near_dominates :
    ∀ᶠ n : ℕ in atTop, Short.tally bank n ≤ (near n).card := by
  filter_upwards [concentration] with n hn
  refine card_le_card ?_
  intro S hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,hn S hs⟩

theorem near_error :
    ∀ᶠ n : ℕ in atTop, (numberOfSets n - (near n).card) * 2^n ≤ numberOfSets n := by
  filter_upwards [near_dominates] with n hn
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hn _)).trans
    ((Short.tally_bound bank n).trans (bank_lower n))

theorem near_limit :
    Tendsto (fun n : ℕ => ((near n).card:ℝ) / numberOfSets n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Short.tally_limit bank bank_lower)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [near_dominates] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hle : (near n).card ≤ numberOfSets n := card_filter_le _ _
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Short.total_pos hn) : (0:ℝ) < numberOfSets n)).mpr
    (by rw [one_mul]; exact_mod_cast hle)

#print axioms near_error
#print axioms near_limit
end
end E1189.Envelope
