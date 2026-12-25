import HyperLimit
import ShortGrowth
import GreedyScale
import ScaleGrowth

/-! An integer-only cutoff requiring one greedy word. -/
namespace E1189.Window
open Finset Real Filter Topology Envelope Short
set_option maxHeartbeats 2000000

def height (n : ℕ) := 26 * (n.sqrt.sqrt + 1)
def target (n : ℕ) := (greedy (n+1) n).prod.divisors.card
def simpleCut (n : ℕ) := (target n - 1) / n^(height n)

theorem target_info {n : ℕ} (hn : 10 ≤ n) :
    0 < target n ∧ log (target n) = information (n+1) (greedy (n+1) n) := by
  have h := (greedy_spec (show 2 ≤ n+1 by omega) n).1
  unfold target
  rw [Layers.divisor_value h.1]
  constructor
  · exact prod_pos fun _ _ => Nat.succ_pos _
  rw [Nat.cast_prod,Real.log_prod (fun p _ => by positivity)]
  simp [information]

theorem approx {n : ℕ} (hn : 10 ≤ n) :
    log (target n) ≤ value (n+1) n ∧ value (n+1) n ≤ log (target n) + 1 := by
  have hn' : 2 ≤ n+1 := by omega
  let ps := greedy (n+1) n
  let p := nextPrime (n+1) ps
  obtain ⟨h,lo,hi⟩ := greedy_spec hn' n
  have hp : Best (n+1) ps p := nextPrime_best hn' ps
  rw [(target_info hn).2, value_exact h hp lo hi.le (Nat.le_succ n)]
  have v := rate_pos (i:=ps.count p) (prime_mem.mp hp.1).1
  have w : 0 ≤ (n:ℝ)-Layers.cost ps := sub_nonneg.mpr (by exact_mod_cast lo)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg v.le w)
  apply add_le_add le_rfl
  have q2 := (prime_mem.mp hp.1).1.two_le
  have q : (0:ℝ) < ↑(p-1) := by exact_mod_cast (show 0 < p-1 by omega)
  have e : (n:ℝ)-Layers.cost ps ≤ ↑(p-1) := sub_le_iff_le_add'.mpr (by exact_mod_cast hi.le)
  refine (mul_le_mul_of_nonneg_left e v.le).trans ?_
  rw [rate, div_mul_cancel₀ _ q.ne']
  exact (profit_bounds _).2.trans (div_le_self (by norm_num) (by simp))

theorem height_ok (n : ℕ) :
    216 * value (n+1) n ≤ (height n:ℝ)^2 := by
  have x : √(n:ℝ) ≤ (↑(n.sqrt.sqrt+1:ℕ):ℝ)^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h : n.sqrt+1 ≤ (n.sqrt.sqrt+1)^2 := Nat.lt_succ_sqrt' n.sqrt
    exact_mod_cast ((Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h 2))
  unfold height
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  linarith only [value_sqrt (n+1) n, x, sq_nonneg (↑(n.sqrt.sqrt+1:ℕ):ℝ)]


theorem cut_bound {n : ℕ} (hn : 10 ≤ n) :
    endpoint n ≤ logCut n + height n * log n := by
  have ll : 0 ≤ log n := le_trans zero_le_one (Scale.logs hn).1
  rcases le_total (endpoint n) (logCut n) with lo|hi
  · exact lo.trans (le_add_of_nonneg_right (by positivity))
  have eq : (endpoint n - logCut n)^2 ≤ ((height n:ℝ)*log n)^2 := by
    rw [mul_pow]
    exact (cutoff_gap hn hi).trans (mul_le_mul_of_nonneg_right
      (height_ok n) (sq_nonneg _))
  exact sub_le_iff_le_add'.mp (le_of_sq_le_sq eq (by positivity))

theorem le_cut {n : ℕ} (hn : 10 ≤ n) : simpleCut n ≤ cutoff Layers.bank n := by
  have nt : 0 < n := by omega
  have l : 0 < target n := (target_info hn).1
  have h : log (target n) ≤ logCut n + height n * log n :=
    (approx hn).1.trans (cut_bound hn)
  have e : log (target n) ≤ log (↑((cutoff Layers.bank n+1) * n^(height n) : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
      Nat.cast_add,Nat.cast_one]
    exact h
  have e' : target n ≤ (cutoff Layers.bank n+1) * n^(height n) := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp e
  unfold simpleCut
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_pos nt _)).mpr
    (lt_of_lt_of_le (Nat.sub_lt l Nat.zero_lt_one) e'))

def count (n : ℕ) := Hyper.divisorSum n (simpleCut n)

theorem sandwich {n : ℕ} (hn : 10 ≤ n) :
    Hyper.F n ≤ count n ∧ count n ≤ numberOfSets n := by
  rw [count, Hyper.divisorSum_large, Hyper.F_eq]
  refine ⟨card_le_card ?_,large_le ..⟩
  intro S hs
  obtain ⟨h,g⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h,lt_of_le_of_lt (le_cut hn) g⟩

theorem simple_error {n : ℕ} (hn : 10 ≤ n) :
    numberOfSets n - count n ≤ numberOfSets n / 2^n :=
  (Nat.sub_le_sub_left (sandwich hn).1 _).trans (Hyper.F_error n)

theorem limit :
    Tendsto (fun n => (count n:ℝ) / numberOfSets n) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hyper.F_limit tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 10] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sandwich hn).1) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 10] with n hn
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (sandwich hn).2) (Nat.cast_nonneg _)

theorem equivalent :
    Tendsto (fun n => (numberOfSets n:ℝ) / count n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using limit.inv₀ one_ne_zero

#print axioms equivalent
#print axioms approx
#print axioms height_ok
#print axioms simple_error
end E1189.Window
