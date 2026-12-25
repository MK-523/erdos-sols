import ProfileLimit
/-! Integer-only test for the typical profile of an lcm.
All slope comparisons are between products of integer powers.
Raising the radius to the eighth power avoids extracting roots. -/
namespace E1189.Envelope
open Finset Real Filter Topology
set_option maxHeartbeats 2000000

def selected (n r p j : ℕ) : Bool :=
  let ps := greedy n r
  let q := nextPrime n ps
  let i := ps.count q
  decide ((i+2)^(p-1) * (j+1)^(q-1) ≤ (j+2)^(q-1) * (i+1)^(p-1))

theorem compareRaw {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (i j : ℕ) :
    (i+2)^(p-1) * (j+1)^(q-1) ≤ (j+2)^(q-1) * (i+1)^(p-1) ↔
      rate q i ≤ rate p j := by
  have pp := hp.two_le
  have pq := hq.two_le
  have pn : 0 < (↑(p-1):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have qn : 0 < (↑(q-1):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  unfold rate profit
  rw [div_le_div_iff₀ qn pn,← Nat.cast_le (α:=ℝ),
    ← Real.log_le_log_iff (by positivity) (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,add_assoc (i:ℝ),add_assoc (j:ℝ),
    one_add_one_eq_two]
  constructor <;> intro c <;> linarith only [c]

theorem selected_spec {n : ℕ} (hn : 2 ≤ n) (r : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    selected n r p j = true ↔ (↑(p-1):ℝ) ≤ critical n r * profit j := by
  have pp := hp.two_le
  have pn : 0 < (↑(p-1):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have pq := (prime_mem.mp (nextPrime_best hn (greedy n r)).1).1
  simp only [selected,critical,decide_eq_true_eq,compareRaw pq hp]
  rw [inv_mul_eq_div,le_div_iff₀ (rate_pos pq),mul_comm]
  exact le_div_iff₀ pn

def digitDistance (n r : ℕ) (h : ℕ → ℕ) : ℕ :=
  ∑ p ∈ primes n, ∑ j ∈ range n,
    if (j < h p ↔ selected n r p j = true) then 0 else p-1

theorem digitDistance_spec {n : ℕ} (hn : 2 ≤ n) (r : ℕ) (h : ℕ → ℕ) :
    (digitDistance n r h:ℝ) = distance n (critical n r) h := by
  unfold digitDistance distance
  rw [Nat.cast_sum]
  refine sum_congr rfl ?_
  intro p hp
  rw [Nat.cast_sum]
  refine sum_congr rfl ?_
  intro j _
  simp only [mismatch,selected_spec hn r (prime_mem.mp hp).1,Nat.cast_ite,Nat.cast_zero]

def retain (n N : ℕ) : Bool :=
  decide ((digitDistance (n+1) n N.factorization)^8 ≤
    3000000^8 * n^7 * (Nat.log 2 n+1)^32)

noncomputable section

def roundedRadius (n : ℕ) : ℝ :=
  3000000 * (root8 n)^7 * ((Nat.log 2 n:ℝ)+1)^4

theorem rounded_power (n : ℕ) :
    (roundedRadius n)^8 = 3000000^8 * (n:ℝ)^7 * ((Nat.log 2 n:ℝ)+1)^32 := by
  have e : (root8 n)^8 = (n:ℝ) := by
    rw [show 8=4*2 by rfl,pow_mul,root8_power,Real.sq_sqrt (by positivity)]
  unfold roundedRadius
  rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm 7 8, pow_mul, e, ← pow_mul]

theorem retain_spec {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    retain n N = true ↔
      distance (n+1) (critical (n+1) n) N.factorization ≤ roundedRadius n := by
  unfold retain
  rw [decide_eq_true_eq,← Nat.cast_le (α:=ℝ)]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    digitDistance_spec (show 2 ≤ n+1 by omega), ← rounded_power]
  rw [← digitDistance_spec (show 2 ≤ n+1 by omega)]
  constructor
  · intro eq
    by_contra! lt
    exact (pow_lt_pow_left₀ lt (by unfold roundedRadius root8; positivity)
      (by decide : 8 ≠ 0)).not_ge eq
  · intro e
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) e _

theorem rounded_sandwich {n : ℕ} (hn : 10 ≤ n) :
    profileRadius n ≤ roundedRadius n ∧ roundedRadius n ≤ 81*profileRadius n := by
  have l := Scale.logs hn
  have hl := lt_of_lt_of_le zero_lt_one l.1
  have hu := Real.log_le_log (show 0 < (n:ℝ) from Nat.cast_pos.mpr (by omega))
    (show (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
  have two : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have lo : log n ≤ (Nat.log 2 n:ℝ)+1 := by
    exact hu.trans (mul_le_of_le_one_right (by positivity) two)
  have hi : (Nat.log 2 n:ℝ)+1 ≤ 3*log n := by linarith [l.2.2,l.1]
  have c : 0 ≤ 3000000 * (root8 n)^7 := by unfold root8; positivity
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le lo 4) c,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 4) c).trans_eq
    (by unfold profileRadius; ring)

/-- A finite filter on the lcm using only natural numbers. -/
def retained (n : ℕ) : Finset (Finset ℕ) :=
  (familyAt n (maxValue n)).filter fun S => retain n (S.lcm id)

theorem retained_le (n : ℕ) : (retained n).card ≤ numberOfSets n := card_filter_le _ _

theorem retained_superset {n : ℕ} (hn : 10 ≤ n) : near n ⊆ retained n := by
  intro S hs
  obtain ⟨h,m⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h,(retain_spec (by omega) _).mpr (m.trans (rounded_sandwich hn).1)⟩

theorem retained_error :
    ∀ᶠ n : ℕ in atTop, (numberOfSets n - (retained n).card) * 2^n ≤ numberOfSets n := by
  filter_upwards [near_error,eventually_ge_atTop 10] with n hn he
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left
    (card_le_card (retained_superset he)) _)).trans hn

theorem retained_limit :
    Tendsto (fun n : ℕ => ((retained n).card:ℝ) / numberOfSets n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' near_limit tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (retained_superset hn)))
      (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 5] with n hn
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Short.total_pos hn) : (0:ℝ) < numberOfSets n)).mpr
    (by rw [one_mul]; exact_mod_cast retained_le n)

#print axioms retained_error
#print axioms retained_limit
#print axioms retain_spec
#print axioms rounded_sandwich
end
end E1189.Envelope
