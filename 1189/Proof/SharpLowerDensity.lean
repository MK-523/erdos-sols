import SharpLower
import SharpLowerFinite

/-! # Exact asymptotic density of the admissible pool

The factorial estimates and a geometric partition give the complementary
bound on the number eliminated. No prime number theorem is used.
-/
namespace E1189.FactorialSieve
open Finset Filter Topology
set_option maxHeartbeats 1800000

theorem pool_quantitative {r x : ℕ} (hr : 2 ≤ r) (hx : smoothThreshold r ≤ x) :
    (1 - Real.log 2) - 13 / (r:ℝ) ≤ ((pool x).card:ℝ) / x ∧
    ((pool x).card:ℝ) / x ≤ (1 - Real.log 2) + 10 / (r:ℝ) := by
  obtain ⟨a,b⟩ := pool_squeeze hr hx
  have l : (1 - (harmonicBlock r:ℝ) - 13 / (r:ℝ)) * x ≤ ((pool x).card:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr a
    push_cast at h
    exact h
  have h : ((pool x).card:ℝ) ≤ (1 - (harmonicBlock r:ℝ) + 9 / (r:ℝ)) * x := by
    have h := (Rat.cast_le (K:=ℝ)).mpr b
    push_cast at h
    exact h
  have px : 0 < (x:ℝ) := Nat.cast_pos.mpr (by unfold smoothThreshold at hx; omega)
  have pr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨lo,hi⟩ := log_two_sandwich r (by omega)
  have gap : 1/(2*(r:ℝ)) ≤ 1/(r:ℝ) := one_div_le_one_div_of_le pr (by linarith)
  have left := (le_div_iff₀ px).mpr l
  have right := (div_le_iff₀ px).mpr h
  constructor
  · linarith only [lo,left]
  · simp only [div_eq_mul_inv] at right gap hi ⊢
    linarith only [hi,right,gap]

private theorem choose_level {e : ℝ} (he : 0 < e) :
    ∃ r : ℕ, 2 ≤ r ∧ 13 / (r:ℝ) < e ∧ 10 / (r:ℝ) < e := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (13 / e) 2)
  have ⟨lt,big⟩ := max_lt_iff.mp hr
  have h : 2 < r := by exact_mod_cast big
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have e1 := (div_lt_iff₀ he).mp lt
  refine ⟨r,h.le,(div_lt_iff₀ rp).mpr ?_,(div_lt_iff₀ rp).mpr ?_⟩ <;> linarith

theorem pool_density :
    Tendsto (fun x : ℕ => ((pool x).card:ℝ) / x) atTop (𝓝 (1 - Real.log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨r,hr,el,_⟩ := choose_level (sub_pos.mpr ht)
    refine eventually_atTop.mpr ⟨smoothThreshold r,fun x hx => ?_⟩
    apply lt_of_lt_of_le _ (pool_quantitative hr hx).1
    linarith only [el]
  · intro t ht
    obtain ⟨r,hr,_,eu⟩ := choose_level (sub_pos.mpr ht)
    refine eventually_atTop.mpr ⟨smoothThreshold r,fun x hx => ?_⟩
    apply lt_of_le_of_lt (pool_quantitative hr hx).2
    linarith only [eu]

#print axioms pool_quantitative
#print axioms pool_density
end E1189.FactorialSieve
