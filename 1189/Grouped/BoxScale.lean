import PoolScale

/-! A single divisor pool using every short list of changes, with no
charge, divisor-count or profile test. Two decodings differ on at most
twice the length bound. -/

namespace E1189.Grouped
open Finset Filter Real Topology
set_option maxHeartbeats 1800000

def boxPool (n : ℕ) :=
  ((Direct.codes n).biUnion (fun w => (Direct.decode n w).divisors)).filter fun d => 1 < d

theorem pool_sub_box (n : ℕ) : supportPool n ⊆ boxPool n := by
  intro d hd
  obtain ⟨h,gt⟩ := mem_filter.mp hd
  obtain ⟨N,hN,hdiv⟩ := mem_biUnion.mp h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hN).1
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w,hw,hdiv⟩,gt⟩

private def used (w : List (ℕ × ℕ)) := w.toFinset.image Prod.fst

private theorem unmodified (n p : ℕ) {w : List (ℕ × ℕ)} (h : p ∉ used w) :
    Direct.readEntry n p w = Direct.readEntry n p [] := by
  have e : (w.toFinset.filter (fun t => t.1 = p)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro t ht he
    exact h (mem_image.mpr ⟨t,ht,he⟩)
  simp [Direct.readEntry,e]

private theorem exp_le {n r : ℕ} {w : List (ℕ × ℕ)}
    (h : w ∈ Direct.words (Direct.symbols n) r) (p : ℕ) :
    Direct.readEntry n p w ≤ n+1 := by
  unfold Direct.readEntry
  dsimp
  split
  · exact (card_filter_le _ _).trans_eq (card_range _)
  apply Finset.sup_le
  intro t ht
  have hm := (Direct.mem_words.mp h).2 t (List.mem_toFinset.mp (mem_filter.mp ht).1)
  exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hm).2)

private theorem decode_factor (n : ℕ) (w : List (ℕ × ℕ)) (p : ℕ) :
    (Direct.decode n w).factorization p =
      if p ∈ Envelope.primes (n+1) then Direct.readEntry n p w else 0 := by
  rw [Direct.decode,Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Envelope.prime_mem.mp hq).1.ne_zero)]
  refine Eq.trans (sum_congr rfl (g:=fun q =>
    if q = p then Direct.readEntry n q w else 0) ?_) ?_
  · intro q hq
    rw [(Envelope.prime_mem.mp hq).1.factorization_pow,Finsupp.single_apply]
  · rw [sum_ite_eq']

private theorem decode_count (n : ℕ) (w : List (ℕ × ℕ)) :
    (Direct.decode n w).divisors.card =
      ∏ p ∈ Envelope.primes (n+1), (Direct.readEntry n p w+1) := by
  have nz : Direct.decode n w ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Envelope.prime_mem.mp hp).1.ne_zero
  have sub : (Direct.decode n w).primeFactors ⊆ Envelope.primes (n+1) := by
    intro p hp
    have hn : (Direct.decode n w).factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa using hp)
    rw [decode_factor] at hn
    exact of_not_not (fun h => hn (if_neg h))
  rw [Nat.card_divisors nz]
  trans ∏ p ∈ Envelope.primes (n+1), ((Direct.decode n w).factorization p+1)
  · refine prod_subset sub ?_
    intro p _ hp
    have h : p ∉ (Direct.decode n w).factorization.support := by simpa using hp
    rw [Finsupp.notMem_support_iff.mp h,zero_add]
  apply prod_congr rfl
  intro p hp
  rw [decode_factor, if_pos hp]

private theorem comparison {n r : ℕ} {w v : List (ℕ × ℕ)}
    (hw : w ∈ Direct.words (Direct.symbols n) r) (hv : v.length ≤ r) :
    (Direct.decode n w).divisors.card ≤ (Direct.decode n v).divisors.card * (n+2)^(2*r) := by
  rw [decode_count,decode_count]
  let U := used w ∪ used v
  let P := Envelope.primes (n+1)
  have hU : U.card ≤ 2*r := by
    have hw' : (used w).card ≤ r :=
      card_image_le.trans ((List.toFinset_card_le _).trans (Direct.mem_words.mp hw).1)
    have hv' : (used v).card ≤ r :=
      card_image_le.trans ((List.toFinset_card_le _).trans hv)
    exact (card_union_le _ _).trans (by omega)
  trans ∏ p ∈ P, (Direct.readEntry n p v + 1) * (if p ∈ U then n+2 else 1)
  · apply prod_le_prod'
    intro p _
    split
    · exact (Nat.succ_le_succ (exp_le hw p)).trans (Nat.le_mul_of_pos_left _ (by omega))
    next he =>
      have off : p ∉ used w ∧ p ∉ used v := by simpa [U] using he
      rw [unmodified _ _ off.1,unmodified _ _ off.2,mul_one]
  rw [prod_mul_distrib,← prod_filter,prod_const]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    ((card_le_card (show P.filter (· ∈ U) ⊆ U from fun p hp => (mem_filter.mp hp).2)).trans hU))

private theorem count_words (n r : ℕ) :
    (Direct.words (Direct.symbols n) r).card ≤ (n+2)^(3*r) := by
  apply (Direct.words_card _ _).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [Direct.symbols,card_product,card_range,← sq,pow_succ _ 2]
  have := Nat.mul_le_mul_left ((n+2)^2) (show 2 ≤ n+2 by omega)
  have := Nat.one_le_pow 2 (n+2) (by omega)
  omega

theorem box_generic {n r : ℕ} (hn : 10 ≤ n) (hr : Direct.budget n ≤ r)
    (h : (Direct.generated n).Nonempty) :
    log ((((Direct.words (Direct.symbols n) r).biUnion fun w =>
      (Direct.decode n w).divisors).filter fun d => 1 < d).card + 1 : ℝ) ≤
      Short.endpoint n + 100 * (r:ℝ) * log n := by
  let W := Direct.words (Direct.symbols n) r
  let D := (W.biUnion fun w => (Direct.decode n w).divisors).filter fun d => 1 < d
  obtain ⟨N,hN⟩ := h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp hN).1
  have hv' := (Direct.mem_words.mp hv).1.trans hr
  rw [Direct.generated_eq] at hN
  let N := Direct.decode n v
  have bound : log (N.divisors.card : ℝ) ≤ Short.endpoint n := by
    have pos : 0 < N.divisors.card := lt_of_le_of_lt (Nat.zero_le _)
      (Hyper.retained_spec.mp (mem_filter.mp hN).1).2.2
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mpr
      (log_divisor_bound (by omega) hN)
  have hf : 1 ≤ N.divisors.card := lt_of_le_of_lt (Nat.zero_le _)
    (Hyper.retained_spec.mp (mem_filter.mp hN).1).2.2
  have hh : D.card ≤ N.divisors.card * (n+2)^(5*r) := by
    apply ((card_filter_le _ _).trans card_biUnion_le).trans
    apply (sum_le_sum (fun w hw => comparison hw hv')).trans
    rw [sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (count_words n r)).trans
    change _ ≤ (Direct.decode n v).divisors.card * _
    rw [show 5*r = 3*r + 2*r by omega,pow_add]
    exact le_of_eq (by ring)
  have hr' : 1 ≤ r := by unfold Direct.budget at hr; omega
  have h1 : D.card + 1 ≤ N.divisors.card * (n+2)^(6*r) := by
    have hx : 1 ≤ N.divisors.card * (n+2)^(5*r) :=
      Nat.mul_pos hf (Nat.pow_pos (by omega))
    rw [show 6*r = 5*r+r by omega, pow_add, ← mul_assoc]
    have he : 2 ≤ (n+2)^r := (show 2 ≤ n+2 by omega).trans (Nat.le_self_pow (by omega) _)
    exact (show D.card+1 ≤ N.divisors.card * (n+2)^(5*r)*2 by omega).trans
      (Nat.mul_le_mul_left _ he)
  have h2 := Real.log_le_log (by positivity : 0 < (D.card:ℝ)+1)
    (show (D.card:ℝ)+1 ≤ ↑N.divisors.card * ((n:ℝ)+2)^(6*r) by exact_mod_cast h1)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul,Nat.cast_ofNat] at h2
  change log ((D.card:ℝ)+1) ≤ _
  have hg := Scale.logs hn
  linarith only [h2,bound,mul_le_mul_of_nonneg_left hg.2.1 (Nat.cast_nonneg (α:=ℝ) r),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (zero_le_one.trans hg.1)]

private theorem word_lower (B : Finset (ℕ × ℕ)) (m : ℕ) :
    B.card ^ m ≤ (Direct.words B m).card := by
  induction m with
  | zero => simp [Direct.words]
  | succ m ih =>
    let f := fun x : (ℕ × ℕ) × List (ℕ × ℕ) => x.1 :: x.2
    have hi : Function.Injective f := by
      intro x y he
      exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    have sub : ((B ×ˢ Direct.words B m).image f) ⊆ Direct.words B (m+1) := by
      intro l hl
      obtain ⟨⟨a,w⟩,h,rfl⟩ := mem_image.mp hl
      obtain ⟨ha,hw⟩ := mem_product.mp h
      rw [Direct.words]
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hw⟩))
    have H := card_le_card sub
    rw [card_image_of_injective _ hi,card_product] at H
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans H

private theorem budget_log {n : ℕ} (hn : 10 ≤ n) :
    Direct.budget n * log n ≤ log ((Direct.codes n).card + 1 : ℝ) := by
  have hl : n ^ Direct.budget n ≤ (Direct.codes n).card := by
    apply le_trans _ (word_lower (Direct.symbols n) (Direct.budget n))
    apply Nat.pow_le_pow_left
    rw [Direct.symbols,card_product,card_range]
    exact (show n ≤ n+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have le := Real.log_le_log (by positivity : 0 < (n:ℝ)^Direct.budget n)
    ((show (n:ℝ)^Direct.budget n ≤ ((Direct.codes n).card : ℝ) by exact_mod_cast hl).trans
      (show ((Direct.codes n).card : ℝ) ≤ (Direct.codes n).card + 1 by linarith))
  rw [log_pow] at le
  exact le

theorem eventually_generated :
    ∀ᶠ n : ℕ in atTop, (Direct.generated n).Nonempty := by
  filter_upwards [Direct.relative.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with n hn
  by_contra he
  have ht : Direct.total n = 0 := by
    rw [Direct.total,not_nonempty_iff_eq_empty.mp he,sum_empty]
  change 0 < (numberOfSets n:ℝ) / Direct.total n at hn
  rw [ht,Nat.cast_zero,div_zero] at hn
  exact lt_irrefl _ hn

theorem box_precision (a : ℕ) :
    Tendsto (fun n : ℕ =>
      (log ((boxPool n).card + 1 : ℝ) / Short.endpoint n - 1) * (log n)^a)
      atTop (𝓝 0) := by
  have lim := (Direct.codes_limit (a+1)).const_mul 3200
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (pool_precision a) lim
  · filter_upwards [eventually_ge_atTop 10, Scale.eventual_pos] with n hn hp
    have hle : log ((supportPool n).card + 1 : ℝ) ≤ log ((boxPool n).card + 1 : ℝ) :=
      Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr
        (card_le_card (pool_sub_box n))) le_rfl)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_right hle hp.le) le_rfl)
      (pow_nonneg (zero_le_one.trans (Scale.logs hn).1) _)
  filter_upwards [eventually_ge_atTop 10,Scale.eventual_pos,Scale.eventual_growth,
    eventually_generated] with n hn hp hg hw
  change 0 < Short.endpoint n at hp
  change √(n:ℝ) ≤ 32 * Short.endpoint n * log n at hg
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 ≤ log n := le_trans zero_le_one (Scale.logs hn).1
  have hc : 0 ≤ log ((Direct.codes n).card + 1 : ℝ) := Real.log_nonneg (by simp)
  have h := mul_le_mul_of_nonneg_right hg (mul_nonneg hc (pow_nonneg hl a))
  have b : log ((boxPool n).card + 1 : ℝ) ≤
      Short.endpoint n + 100 * (Direct.budget n:ℝ) * log n := box_generic hn le_rfl hw
  have v : log ((boxPool n).card + 1 : ℝ) ≤
      Short.endpoint n + 100 * log ((Direct.codes n).card + 1 : ℝ) := by
    linarith only [b,budget_log hn]
  have u := mul_le_mul_of_nonneg_right v
    (mul_nonneg (pow_nonneg hl a) (Real.sqrt_nonneg (n:ℝ)))
  rw [show log ((boxPool n).card + 1 : ℝ) / Short.endpoint n - 1 =
    (log ((boxPool n).card + 1 : ℝ) - Short.endpoint n) / Short.endpoint n by
      rw [sub_div,div_self hp.ne'],div_mul_eq_mul_div,← mul_div_assoc,pow_succ,
    div_le_div_iff₀ hp (Real.sqrt_pos.mpr pos)]
  linarith only [h,u]

theorem box_limit :
    Tendsto (fun n : ℕ => log ((boxPool n).card + 1 : ℝ) / Short.endpoint n)
      atTop (𝓝 1) := by
  simpa using (box_precision 0).add_const 1

#print axioms box_generic
#print axioms pool_sub_box
#print axioms box_precision
#print axioms box_limit

end E1189.Grouped
