import SecondEstimate
import Structure1189

/-! # The second-order count for irreducible sets

The finite knapsack estimate is already a theorem about the set of covers
admitting no proper covering subset after arbitrary reassignment. Here the
only analytic input is a triangularly weighted prime estimate. -/
noncomputable section
namespace E1189.Second
open Finset Real Filter Topology
set_option maxHeartbeats 2000000

def gain (j : ℕ) : ℝ := log (1+1/((j:ℝ)+1))
def tau0 : ℝ := tau gain
def beta0 : ℝ := beta gain (logsOf gain)

theorem gain_eq : gain = Envelope.profit := by
  funext j
  have p : 0 < (j:ℝ)+1 := by positivity
  have q : 0 < (j:ℝ)+1+1 := by positivity
  unfold gain Envelope.profit
  rw [← Real.log_div q.ne' p.ne',add_div,div_self p.ne']

theorem gain_pos (j : ℕ) : 0 < gain j := by
  rw [gain_eq]
  exact lt_of_lt_of_le (by positivity) (Envelope.profit_bounds j).1

theorem gain_ub (j : ℕ) : gain j ≤ 1/((j:ℝ)+1) := by
  rw [gain_eq]
  exact (Envelope.profit_bounds j).2

theorem gain_data : Gains gain (logsOf gain) radius (6*(1+Scale.coeff 3)) := by
  apply gain_control gain_pos gain_ub _ (fun _ h => Scale.logpow 3 h)
  unfold Scale.coeff
  positivity

theorem tau0_pos : 0 < tau0 := gain_data.tau_pos

theorem constant_series :
    Tendsto (fun n => ∑ j ∈ range n, gain j ^ 2) atTop (𝓝 tau0) ∧
    Tendsto (fun n => ∑ j ∈ range n, gain j ^ 2 * log (gain j)) atTop (𝓝 beta0) :=
  ⟨tau_series gain_data,beta_series gain_data⟩

theorem price_eq (n r : ℕ) : priceValue gain n r = Envelope.value (n+1) r := by
  rw [gain_eq]
  rfl

theorem conditional (hp : PrimeKernel.TriangularError) :
    Formula (fun k : ℕ => Real.log (Results.I k)) tau0 beta0 := by
  have hu : ∀ j, gain j ≤ 1 := by
    intro j
    exact (gain_ub j).trans ((div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr (by simp))
  refine second_estimate hp gain_data hu (fun _ h => Scale.logpow 3 h)
    (fun _ h => Scale.logpow 6 h) ?_ ?_ ?_
  · intro n i j hij
    rw [price_eq,price_eq]
    exact Envelope.value_mono _ hij
  · intro n r
    rw [price_eq]
    exact Envelope.value_nonneg _ _
  · filter_upwards [eventually_ge_atTop 10] with n hn
    simp_rw [price_eq, Results.original]
    exact Scale.error hn

theorem from_theta (hp : PrimeKernel.ThetaError) :
    Formula (fun k : ℕ => Real.log (Results.I k)) tau0 beta0 :=
  conditional (PrimeKernel.transfer hp)

#print axioms constant_series
#print axioms from_theta
end E1189.Second
