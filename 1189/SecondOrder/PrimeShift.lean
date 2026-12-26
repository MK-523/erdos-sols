import PrimeAbel

/-! Replacing p by p−1 costs at most two units of the triangular sum. -/
noncomputable section
namespace E1189.PrimeKernel
open Finset
set_option maxHeartbeats 1000000

theorem segment_exists {u : ℝ} (hu : 1 ≤ u) : ∃ n : ℕ, ⌊u⌋₊ = n+1 ∧ Segment u n := by
  have h := (Nat.one_le_floor_iff u).mpr hu
  have h1 := Nat.floor_le (by linarith : 0 ≤ u)
  have h2 := Nat.lt_floor_add_one u
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ⌊u⌋₊ = n+1 := ⟨⌊u⌋₊-1, by omega⟩
  rw [hn,Nat.cast_succ] at h1 h2
  exact ⟨n,hn,h1,by linarith⟩

theorem shifted_sum {u : ℝ} {n : ℕ} (s : Segment u n) (hf : ⌊u⌋₊ = n+1) :
    u * P u =
      Q u (n+1) + ((total flag n + flag (n+1)*(u-((n:ℝ)+1))) / u) := by
  have hu := s.pos
  have step : ∑ p ∈ (range (⌊u+1⌋₊+1)).filter Nat.Prime, max (u - (↑(p-1) : ℝ)) 0
      = ∑ i ∈ range (n+2), flag i * (u-i) := by
    rw [Nat.floor_add_one hu.le,hf,sum_filter,sum_range_succ']
    simp only [Nat.not_prime_zero,if_false,add_zero,Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have h' : (i:ℝ) ≤ u := (show (i:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast Nat.le_of_lt_succ h).trans s.low
    rw [max_eq_left (sub_nonneg.mpr h')]
    unfold flag
    split <;> simp
  unfold P
  rw [step,sum_range_succ,Nat.cast_succ]
  have main : ∑ i ∈ range (n+1), flag i * (u-i) =
      u * Q u (n+1) + total flag n := by
    unfold Q total
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold wt
    field_simp
    ring
  rw [main]
  field_simp
  ring

theorem shift_bound {u : ℝ} {n : ℕ} (s : Segment u n) (hf : ⌊u⌋₊ = n+1) :
    |u*P u - Q u (n+1)| ≤ 2 := by
  have hu := s.pos
  have h1 : total flag n ≤ ∑ _i ∈ range (n+1), (1:ℝ) :=
    sum_le_sum fun i _ => (flag_bounds i).2
  have h0 : 0 ≤ total flag n := sum_nonneg fun i _ => (flag_bounds i).1
  simp at h1
  have hd := sub_nonneg.mpr s.low
  have he := mul_le_mul (flag_bounds (n+1)).2
    (show u-((n:ℝ)+1) ≤ 1 by linarith only [s.high]) hd zero_le_one
  rw [shifted_sum s hf,add_sub_cancel_left,abs_of_nonneg
    (div_nonneg (add_nonneg h0 (mul_nonneg (flag_bounds (n+1)).1 hd)) hu.le),div_le_iff₀ hu]
  linarith only [s.low,s.one,h1,he]

end E1189.PrimeKernel
