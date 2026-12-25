import GreedyValue

/-! Quantitative bounds on the last greedy stage and the loss from
leaving the final interval unfilled for the binary completion. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {ps : List ℕ} {p : ℕ}

theorem Ready.below (h : Ready n ps) (hp : p ∈ ps) (q : ℕ)
    (hq : q < p) (prime : q.Prime) : q ∈ ps := by
  by_contra hn
  have H := h.2 p (h.1 p hp) 0 (List.count_pos_iff.mpr hp)
    q (prime_mem.mpr ⟨prime,hq.le.trans (prime_mem.mp (h.1 p hp)).2⟩)
  rw [List.count_eq_zero_of_not_mem hn] at H
  have lt : rate p 0 < rate q 0 := by
    have := prime.two_le
    exact div_lt_div_of_pos_left (profit_pos 0)
      (by exact_mod_cast (show 0 < q-1 by omega))
      (by exact_mod_cast (show q-1 < p-1 by omega))
  exact lt.not_ge H

theorem Ready.three {m : ℕ} (h : Ready n ps) (hp : Best n ps p) (hm : 10 ≤ m)
    (hn : m ≤ n) (hstop : m-2 < cost ps + (p-1)) : 3 ∈ ps := by
  by_contra h3
  have hp3 : p ≤ 3 := le_of_not_gt (fun l => h3 (hp.earlier _ l Nat.prime_three))
  have htwo : 2 ∈ primes n := prime_mem.mpr ⟨Nat.prime_two,by omega⟩
  have hthree : 3 ∈ primes n := prime_mem.mpr ⟨Nat.prime_three,by omega⟩
  have eq : cost ps = ps.count 2 := by
    rw [← total_cost h.1,sum_eq_single_of_mem 2 htwo]
    · simp
    intro q hq hneq
    have l := (prime_mem.mp hq).1.two_le
    have no : q ∉ ps := by
      intro hq'
      rcases (show q = 3 ∨ 3 < q by omega) with rfl|lt
      · exact h3 hq'
      · exact h3 (h.below hq' 3 lt Nat.prime_three)
    rw [List.count_eq_zero_of_not_mem no,mul_zero]
  have cmp := h.2 2 htwo 4 (by omega) 3 hthree
  rw [List.count_eq_zero_of_not_mem h3] at cmp
  have lo := (profit_bounds 0).1
  have hi := (profit_bounds 4).2
  norm_num [rate] at cmp lo hi
  linarith

theorem step_ratio (hp : Best n ps p) (q : ℕ) (hq : q ∈ primes n) :
    p-1 < (q-1) * (ps.count q+2) := by
  have pq := (prime_mem.mp hq).1.two_le
  have pp := (prime_mem.mp hp.1).1.two_le
  have pn : (0:ℝ) < ↑(p-1) := by exact_mod_cast (show 0 < p-1 by omega)
  have qn : (0:ℝ) < ↑(q-1) := by exact_mod_cast (show 0 < q-1 by omega)
  have hi : profit (ps.count p) < 1 := by
    apply lt_of_le_of_lt (profit_mono (Nat.zero_le _))
    have := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
    norm_num [profit] at *
    exact this
  have c := (div_le_div_iff₀ qn pn).mp (hp.2 q hq)
  have d := lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (profit_bounds (ps.count q)).1 pn.le).trans c) (mul_lt_mul_of_pos_right hi qn)
  rw [one_mul,one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)] at d
  rw [add_assoc, one_add_one_eq_two] at d
  exact_mod_cast d

theorem binary_supply (hp : Best n ps p) : p-2 ≤ ps.count 2 := by
  have hn : 2 ≤ n := (prime_mem.mp hp.1).1.two_le.trans (prime_mem.mp hp.1).2
  have h := step_ratio hp 2 (prime_mem.mpr ⟨Nat.prime_two,hn⟩)
  omega

theorem information_nonneg (n : ℕ) (ps : List ℕ) : 0 ≤ information n ps :=
  sum_nonneg fun _ _ => Real.log_nonneg (by simp)

theorem tail_cost (h : Ready n ps) (hp : Best n ps p) (hc : cost ps ≤ n) :
    (↑(p-1):ℝ) * information n ps ≤ 3 * (cost ps:ℝ) * Real.log ((n:ℝ)+1) := by
  unfold information
  rw [mul_sum,← total_cost h.1,Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro q hq
  by_cases hz : ps.count q = 0
  · simp [hz]
  have hj := (List.count_le_length (a:=q) (l:=ps)).trans ((count_le_cost h.1).trans hc)
  have l : p-1 ≤ 3 * ((q-1) * ps.count q) := by
    refine (step_ratio hp q hq).le.trans ?_
    rw [← mul_assoc, mul_comm 3, mul_assoc, mul_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  exact mul_le_mul (by exact_mod_cast l)
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1))
    (Real.log_nonneg (by simp)) (by positivity)

theorem final_stage_bound (h : Ready n ps) (hp : Best n ps p) (hc : cost ps ≤ n)
    (r : ℕ) (hr : r ≤ cost ps + 3 * (p-1)) :
    value n r ≤ information n ps + 3 := by
  have pp := (prime_mem.mp hp.1).1.two_le
  have hnp : 0 < (↑(p-1):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have l : (r:ℝ)-cost ps ≤ 3 * ↑(p-1) := sub_le_iff_le_add'.mpr (by exact_mod_cast hr)
  refine (affine_bound h hp hc r).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left l
    (div_nonneg (profit_pos _).le hnp.le)).trans ?_
  rw [mul_left_comm, div_mul_cancel₀ _ hnp.ne']
  have lt : profit (ps.count p) ≤ 1 :=
    (profit_bounds _).2.trans (div_le_self (by norm_num) (by simp))
  linarith

theorem final_area {m : ℕ} (h : Ready n ps) (hp : Best n ps p)
    (hn : m ≤ n) (hc : cost ps ≤ m) (hstop : m-2 < cost ps + (p-1)) :
    ∑ r ∈ range m, value n (r+1) ≤
      ∑ r ∈ range (cost ps), value n (r+1) +
        (m:ℝ) * (9 * Real.log ((n:ℝ)+1) + 3) := by
  have pp := (prime_mem.mp hp.1).1.two_le
  rw [← sum_range_add_sum_Ico _ hc]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (g:=fun _ => information n ps + 3) (fun k hk =>
    final_stage_bound h hp (hc.trans hn) _ (by have := mem_Ico.mp hk; omega))).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_add]
  have rem : (↑(m-cost ps):ℝ) ≤ 3 * ↑(p-1) := by
    exact_mod_cast (show m-cost ps ≤ 3 * (p-1) by omega)
  have rem' : (↑(m-cost ps):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m (cost ps))
  have info := mul_le_mul_of_nonneg_right rem (information_nonneg n ps)
  have cmp := tail_cost h hp (hc.trans hn)
  have lv := mul_le_mul_of_nonneg_right (show (cost ps:ℝ) ≤ m by exact_mod_cast hc)
    (Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))
  linarith only [info, cmp, lv, rem']

#print axioms final_area
end
end E1189.Envelope
