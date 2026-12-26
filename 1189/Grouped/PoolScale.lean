import Structure1189

/-!
# Size of a single pool of possible moduli
The union of the divisors of all retained periods has the same logarithmic
size as the optimal individual divisor set, to all logarithmic orders.
-/

namespace E1189.Grouped
open Finset Filter Real Topology
set_option maxHeartbeats 1600000

def supportPool (n : ℕ) := ((Direct.generated n).biUnion Nat.divisors).filter fun d => 1 < d

noncomputable section

private lemma cost_eq (ps : List ℕ) :
    Layers.cost ps = (ps.map (fun p => p-1)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [Layers.cost,ih,List.map_cons,List.sum_cons,add_comm]

theorem log_divisor_bound {n N : ℕ} (hn : 1 ≤ n) (h : N ∈ Window.candidates n) :
    (N.divisors.card:ℝ) ≤ exp (Short.endpoint n) := by
  obtain ⟨nz,hc,_⟩ := Hyper.retained_spec.mp (mem_filter.mp h).1
  let ps := N.primeFactorsList
  have hp : ∀ p ∈ ps, p ∈ Envelope.primes (n+1) := by
    intro p hm
    have eq := Layers.count_factor (ps:=N.primeFactorsList)
      (fun _ hx => Nat.prime_of_mem_primeFactorsList hx) p
    rw [Nat.prod_primeFactorsList nz] at eq
    have hx : N.factorization p ≠ 0 := by
      rw [eq]
      exact (List.count_pos_iff.mpr hm).ne'
    exact ((Window.candidate h).2.1 p hx).1
  have hcost : Layers.cost ps ≤ n := by
    rw [cost_eq]
    exact hc
  have eq : N.divisors.card = ∏ p ∈ Envelope.primes (n+1), (ps.count p + 1) := by
    rw [← Layers.divisor_value hp]
    simp only [ps,Nat.prod_primeFactorsList nz]
  rw [eq, ← log_le_iff_le_exp (by positivity),Nat.cast_prod,log_prod (fun _ _ => by positivity)]
  simp only [Nat.cast_add,Nat.cast_one]
  exact Envelope.entropy_upper (show 2 ≤ n+1 by omega) (Nat.le_succ _)
    (fun p => ps.count p)
    (fun _ _ => List.count_le_length.trans ((Envelope.count_le_cost hp).trans
      (hcost.trans (Nat.le_succ _)))) ((Envelope.total_cost hp).trans_le hcost)

theorem pool_upper {n : ℕ} (hn : 1 ≤ n) :
    log ((supportPool n).card + 1 : ℝ) ≤
      log ((Window.candidates n).card + 1 : ℝ) + Short.endpoint n := by
  have le : (supportPool n).card ≤ ∑ N ∈ Window.candidates n, N.divisors.card := by
    rw [supportPool, Direct.generated_eq]
    exact (card_filter_le _ _).trans card_biUnion_le
  have hl : ((supportPool n).card:ℝ) ≤
      (Window.candidates n).card * exp (Short.endpoint n) := by
    apply (Nat.cast_le.mpr le).trans
    rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ h => log_divisor_bound hn h)
  rw [log_le_iff_le_exp (by positivity), exp_add,exp_log (by positivity),add_mul,one_mul]
  exact add_le_add hl (Real.one_le_exp (Envelope.value_nonneg _ _))

private theorem lower_pool {n : ℕ} (hn : 10 ≤ n)
    (con : ∀ S ∈ Short.large n (Short.cutoff Layers.bank n),
      Envelope.distance (n+1) (Envelope.critical (n+1) n) (S.lcm id).factorization ≤
        Envelope.profileRadius n)
    (pos : 0 < (Hyper.F n:ℝ) / numberOfSets n) :
    Short.logCut n ≤ log ((supportPool n).card+1 : ℝ) := by
  have hp : 0 < Hyper.F n := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div] at pos
    exact lt_irrefl _ pos
  rw [Hyper.F_eq,Short.tally] at hp
  obtain ⟨S,hs⟩ := card_pos.mp hp
  obtain ⟨hs0,hsbig⟩ := mem_filter.mp hs
  obtain ⟨hir,hcard,_⟩ := familyAt_spec.mp hs0
  have hret := (mem_filter.mp (Envelope.retained_superset hn
    (show S ∈ Envelope.near n from mem_filter.mpr ⟨hs0,con S hs⟩))).2
  let N := S.lcm id
  have nz : N ≠ 0 := lcm_ne_zero_iff.mpr fun _ hd =>
    (lt_trans Nat.zero_lt_one (hir.1 _ hd)).ne'
  have gt : n < N.divisors.card := by
    rw [← hcard]
    apply card_lt_card
    refine ssubset_def.mpr ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,nz⟩,?_⟩
    intro sub
    exact (lt_irrefl 1) (hir.1 1 (sub (Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩)))
  have hg : N ∈ Direct.generated n := by
    rw [Direct.generated_eq]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Hyper.period_covered hir hcard,nz,
      by rw [Hyper.tau_eq]; exact max_lt gt ((Window.le_cut hn).trans_lt hsbig)⟩,hret⟩
  have sub : N.divisors ⊆ insert 1 (supportPool n) := by
    intro d hd
    by_cases eq : d = 1
    · exact mem_insert.mpr (Or.inl eq)
    have p := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero nz)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_biUnion.mpr ⟨N,hg,hd⟩,by omega⟩))
  have hle : Short.cutoff Layers.bank n + 1 ≤ (supportPool n).card + 1 :=
    le_trans hsbig ((card_le_card sub).trans (card_insert_le _ _))
  exact Real.log_le_log (by positivity) (by exact_mod_cast hle)

theorem pool_precision (a : ℕ) :
    Tendsto (fun n : ℕ =>
      (log ((supportPool n).card + 1 : ℝ) / Short.endpoint n - 1) * (log n)^a)
      atTop (𝓝 0) := by
  have lim := (Window.candidates_limit (a+1)).const_mul 32
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (Short.cutoff_log_limit a) lim
  · filter_upwards [eventually_ge_atTop 10, Envelope.concentration, Scale.eventual_pos,
      Hyper.F_limit.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn con hp h
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_right (lower_pool hn con h) hp.le) le_rfl)
      (pow_nonneg (zero_le_one.trans (Scale.logs hn).1) _)
  filter_upwards [eventually_ge_atTop 10,Scale.eventual_pos,Scale.eventual_growth] with n hn hp hg
  change 0 < Short.endpoint n at hp
  change √(n:ℝ) ≤ 32 * Short.endpoint n * log n at hg
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 ≤ log n := le_trans zero_le_one (Scale.logs hn).1
  have hc : 0 ≤ log ((Window.candidates n).card + 1 : ℝ) := Real.log_nonneg (by simp)
  have h := mul_le_mul_of_nonneg_right hg (mul_nonneg hc (pow_nonneg hl a))
  have v := mul_le_mul_of_nonneg_right (pool_upper (show 1 ≤ n by omega))
    (mul_nonneg (pow_nonneg hl a) (Real.sqrt_nonneg (n:ℝ)))
  rw [show log ((supportPool n).card + 1 : ℝ) / Short.endpoint n - 1 =
    (log ((supportPool n).card + 1 : ℝ) - Short.endpoint n) / Short.endpoint n by
      rw [sub_div,div_self hp.ne'],div_mul_eq_mul_div,← mul_div_assoc,pow_succ,
    div_le_div_iff₀ hp (Real.sqrt_pos.mpr pos)]
  linarith only [h,v]

theorem pool_limit :
    Tendsto (fun n : ℕ => log ((supportPool n).card + 1 : ℝ) / Short.endpoint n)
      atTop (𝓝 1) := by
  simpa using (pool_precision 0).add_const 1

#print axioms pool_limit
#print axioms pool_precision

end
end E1189.Grouped
