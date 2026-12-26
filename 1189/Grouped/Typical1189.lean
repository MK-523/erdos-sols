import PowerAllowance
import BoxMember
import BoxScale

/-! A deterministic equivalent indexed by a single set of moduli.
Membership is a test on one integer. There is no prescribed lcm.
The permitted number of prime exceptions is floor(n^(15/32)). -/
noncomputable section
namespace E1189.Grouped
open Finset Real Filter Topology
open scoped Classical
set_option maxHeartbeats 1400000

def typical (n : ℕ) :=
  (((Direct.words (Direct.symbols n) (allowance n)).biUnion fun w =>
    (Direct.decode n w).divisors).filter fun d => 1 < d)

theorem membership (n d : ℕ) :
    d ∈ typical n ↔ 1 < d ∧
      (∀ p, d.factorization p ≠ 0 → p ∈ Envelope.primes (n+1) ∧ d.factorization p ≤ n+1) ∧
      ((Envelope.primes (n+1)).filter fun p =>
        Direct.readEntry n p [] < d.factorization p).card ^ 32 ≤ n^15 := by
  unfold typical
  rw [box_iff_with,admissibleWith,allowance_iff]

theorem valid_typical (n : ℕ) : Valid (typical n) :=
  fun d hd => ((membership n d).mp hd).1

theorem support_subset : ∀ᶠ n : ℕ in atTop, supportPool n ⊆ typical n := by
  filter_upwards [covers_budget] with n hn
  apply (pool_sub_box n).trans
  intro d hd
  obtain ⟨h,f,g⟩ := box_iff.mp hd
  exact box_iff_with.mpr ⟨h,f,g.trans hn⟩

theorem typical_precision (a : ℕ) :
    Tendsto (fun n : ℕ => (log ((typical n).card + 1 : ℝ) / Short.endpoint n - 1) *
      (log n)^a) atTop (𝓝 0) := by
  have lim := (allowance_small (a+2)).const_mul 3200
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (pool_precision a) lim
  · filter_upwards [eventually_ge_atTop 10,Scale.eventual_pos,support_subset] with n hn hp hs
    have hle : log ((supportPool n).card + 1 : ℝ) ≤ log ((typical n).card + 1 : ℝ) :=
      Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr (card_le_card hs)) le_rfl)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_right hle hp.le) le_rfl)
      (pow_nonneg (zero_le_one.trans (Scale.logs hn).1) _)
  filter_upwards [eventually_ge_atTop 10,Scale.eventual_pos,Scale.eventual_growth,
    eventually_generated,covers_budget] with n hn hp hg hw hr
  change 0 < Short.endpoint n at hp
  change √(n:ℝ) ≤ 32 * Short.endpoint n * log n at hg
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 ≤ log n := le_trans zero_le_one (Scale.logs hn).1
  have h := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (allowance n)) (pow_nonneg hl (a+1)))
  have v : log ((typical n).card + 1 : ℝ) ≤
      Short.endpoint n + 100 * (allowance n:ℝ) * log n := box_generic hn hr hw
  have u := mul_le_mul_of_nonneg_right v
    (mul_nonneg (pow_nonneg hl a) (Real.sqrt_nonneg (n:ℝ)))
  rw [show log ((typical n).card + 1 : ℝ) / Short.endpoint n - 1 =
    (log ((typical n).card + 1 : ℝ) - Short.endpoint n) / Short.endpoint n by
      rw [sub_div,div_self hp.ne'],div_mul_eq_mul_div,← mul_div_assoc,pow_add,
    div_le_div_iff₀ hp (Real.sqrt_pos.mpr pos)]
  rw [pow_succ] at h
  linarith only [h,u]

theorem typical_limit :
    Tendsto (fun n : ℕ => log ((typical n).card + 1 : ℝ) / Short.endpoint n)
      atTop (𝓝 1) := by
  simpa using (typical_precision 0).add_const 1

def deterministic (n : ℕ) := countOn (typical n) n

theorem finite_error {n : ℕ} (hn : 10 ≤ n) :
    finiteMain n ≤ Results.I n ∧ (Results.I n - finiteMain n) * 2^n ≤ Results.I n :=
  ⟨(finite_sandwich n).2, (Nat.mul_le_mul_right _
    (Nat.sub_le_sub_left (finite_sandwich n).1 _)).trans (Results.relative_error hn).2⟩

lemma bounded {V W : Finset ℕ} (hv : Valid V) (hw : Valid W) (h : V ⊆ W) (n : ℕ) :
    countOn V n ≤ countOn W n := by
  rw [countOn_eq hv,countOn_eq hw]
  apply card_le_card
  intro S hs
  obtain ⟨hs,irr⟩ := mem_filter.mp hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans h,card⟩,irr⟩

theorem typical_sandwich :
    ∀ᶠ n in atTop, Direct.total n ≤ deterministic n ∧ deterministic n ≤ Results.I n := by
  filter_upwards [support_subset] with n sub
  exact ⟨(sandwich n).1.trans (bounded (valid_domain (Direct.generated n))
    (valid_typical n) sub n),countOn_le (valid_typical n) n⟩

theorem relative_error :
    ∀ᶠ n in atTop, deterministic n ≤ Results.I n ∧
      (Results.I n - deterministic n)*2^n ≤ Results.I n := by
  filter_upwards [typical_sandwich,Results.direct_error] with n h he
  exact ⟨h.2,(Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h.1 _)).trans he.2⟩

theorem forward :
    Tendsto (fun n => (deterministic n : ℝ) / Results.I n) atTop (𝓝 1) := by
  have lim : Tendsto (fun n => (Direct.total n : ℝ) / Results.I n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using Results.direct_limit.inv₀ one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [typical_sandwich] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _)
  filter_upwards [typical_sandwich] with n h
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h.2) (Nat.cast_nonneg _)

theorem equivalent :
    Tendsto (fun n => (Results.I n : ℝ) / deterministic n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using forward.inv₀ one_ne_zero

#print axioms membership
#print axioms typical_precision
#print axioms finite_error
#print axioms relative_error
#print axioms equivalent
end E1189.Grouped

