import GreedyExact

/-! An elementary upper bound on fractional value, and an inverse
bound for the supporting slope. Neither requires prime distribution. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000

theorem squares (n : ℕ) : ∑ j ∈ range n, (profit j)^2 ≤ 2 := by
  let f (j : ℕ) : ℝ := 2 / ((j:ℝ)+1)
  have b (j : ℕ) : (profit j)^2 ≤ f j - f (j+1) := by
    refine (pow_le_pow_left₀ (profit_pos j).le (profit_bounds j).2 2).trans ?_
    unfold f
    rw [Nat.cast_succ]
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  refine (sum_le_sum (s:=range n) fun j _ => b j).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

theorem price_upper (n r : ℕ) (x : ℝ) (hx : 0 < x) :
    value n r ≤ x⁻¹ * r + 2*x := by
  refine (value_le_price _ _ (inv_pos.mpr hx).le).trans ?_
  unfold price surplus
  rw [sum_comm]
  refine add_le_add le_rfl ?_
  have b (j : ℕ) : ∑ p ∈ primes n, max (profit j - x⁻¹ * ↑(p-1)) 0 ≤ x * (profit j)^2 := by
    let S := (primes n).filter fun p => x⁻¹ * ↑(p-1 : ℕ) < profit j
    have hj := profit_pos j
    have card : (S.card:ℝ) ≤ x * profit j := by
      rcases S.eq_empty_or_nonempty with z|ne
      · rw [z,card_empty,Nat.cast_zero]
        positivity
      have hm := S.max'_mem ne
      have sub : S ⊆ Icc 2 (S.max' ne) := fun p hp => mem_Icc.mpr
        ⟨(prime_mem.mp (mem_filter.mp hp).1).1.two_le,le_max' _ _ hp⟩
      have cc := card_le_card sub
      rw [Nat.card_Icc] at cc
      have d := (mem_filter.mp hm).2
      rw [inv_mul_eq_div,div_lt_iff₀ hx,mul_comm] at d
      exact le_trans (by exact_mod_cast (show S.card ≤ S.max' ne -1 by omega)) d.le
    have eq : ∑ p ∈ primes n, max (profit j - x⁻¹ * ↑(p-1)) 0 =
        ∑ p ∈ S, max (profit j - x⁻¹ * ↑(p-1)) 0 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt
        (fun lt => hn (mem_filter.mpr ⟨hp,lt⟩))))
    rw [eq]
    refine (sum_le_sum (g:=fun _ => profit j) (fun _ _ =>
      max_le (sub_le_self _ (by positivity)) hj.le)).trans ?_
    rw [sum_const,nsmul_eq_mul,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right card hj.le
  refine (sum_le_sum (s:=range n) (fun j _ => b j)).trans ?_
  rw [← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (squares n) hx.le

theorem value_sqrt (n r : ℕ) : value n r ≤ 3 * Real.sqrt (r:ℝ) := by
  by_cases hz : r = 0
  · subst r
    rw [Nat.cast_zero,Real.sqrt_zero,mul_zero]
    refine (value_le_price n 0 (show (0:ℝ) ≤ 1 by norm_num)).trans ?_
    unfold price
    rw [Nat.cast_zero,mul_zero,zero_add]
    refine sum_nonpos ?_
    intro p hp
    have pp := (prime_mem.mp hp).1.two_le
    apply sum_nonpos
    intro j _
    have c : profit j ≤ 1 := (profit_bounds _).2.trans (div_le_self (by norm_num) (by simp))
    rw [one_mul]
    exact max_le (sub_nonpos.mpr (c.trans
      (by exact_mod_cast (show 1 ≤ p-1 by omega)))) le_rfl
  have hp : 0 < Real.sqrt (r:ℝ) := by positivity
  refine (price_upper n r _ hp).trans ?_
  have e : (Real.sqrt (r:ℝ))⁻¹ * r = Real.sqrt (r:ℝ) := by
    rw [inv_mul_eq_div, div_eq_iff hp.ne', ← sq,Real.sq_sqrt (by positivity)]
  rw [e]
  linarith

#print axioms value_sqrt

/-- Reciprocal of the next marginal gain per unit of cost. -/
def critical (n r : ℕ) : ℝ :=
  let ps := greedy n r
  let p := nextPrime n ps
  (rate p (ps.count p))⁻¹

theorem rate_pos {p i : ℕ} (hp : p.Prime) : 0 < rate p i := by
  have := hp.two_le
  exact div_pos (profit_pos _) (by exact_mod_cast (show 0 < p-1 by omega))

theorem critical_pos {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : 0 < critical n r :=
  inv_pos.mpr (rate_pos (prime_mem.mp (nextPrime_best hn _).1).1)

theorem critical_price {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) :
    value n r = price n r (critical n r)⁻¹ := by
  let ps := greedy n r
  let p := nextPrime n ps
  obtain ⟨h,hl,hh⟩ := greedy_spec hn r
  have hp := nextPrime_best hn ps
  rw [value_formula hn hr,critical,inv_inv]
  unfold price
  rw [sum_congr rfl (profit_sum h hp (hl.trans hr)),sum_sub_distrib,← mul_sum,
    ← Nat.cast_sum, total_cost h.1]
  simp only [information,ps]
  ring

theorem critical_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) :
    critical n r * (value n r - 1) ≤ 3 * r * Real.log ((n:ℝ)+1) := by
  let ps := greedy n r
  let p := nextPrime n ps
  let x := critical n r
  have hx : 0 < x := critical_pos hn r
  obtain ⟨h,hl,hh⟩ := greedy_spec hn r
  have hp := nextPrime_best hn ps
  have cmp : value n r - 1 ≤ information n ps := sub_le_iff_le_add.mpr
    (stage_bound h hp (hl.trans hr) r hh.le)
  have l := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  refine (mul_le_mul_of_nonneg_left cmp hx.le).trans ?_
  refine le_trans (b:=3 * (cost ps:ℝ) * Real.log ((n:ℝ)+1)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hl) (by norm_num)) l)
  unfold information
  rw [mul_sum,← total_cost h.1,Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro q hq
  by_cases hz : ps.count q = 0
  · simp [hz]
    positivity
  have hj := (List.count_le_length (a:=q) (l:=ps)).trans
    ((count_le_cost h.1).trans (hl.trans hr))
  have b : x ≤ 3 * ↑((q-1) * ps.count q) := by
    have pp := (prime_mem.mp hq).1.two_le
    have qn : 0 < (↑(q-1):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
    have upper : profit (ps.count q) ≤ x⁻¹ * ↑(q-1) := by
      have e : x⁻¹ = rate p (ps.count p) := inv_inv _
      rw [e]
      exact (div_le_iff₀ qn).mp (hp.2 _ hq)
    have c := (profit_bounds _).1.trans upper
    rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) hx,one_mul] at c
    refine c.trans ?_
    rw [add_assoc,one_add_one_eq_two]
    exact_mod_cast (show (q-1)*(ps.count q + 2) ≤ 3*((q-1)*ps.count q) by
      rw [← mul_assoc,mul_comm 3,mul_assoc,mul_comm 3]
      exact Nat.mul_le_mul_left _ (by omega))
  exact mul_le_mul b
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1))
    (Real.log_nonneg (by simp)) (by positivity)

#print axioms critical_bound
end
end E1189.Envelope
