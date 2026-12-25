import GreedyLower

/-! The fractional envelope has an exact elementary evaluation. The list
of all completed layers and the next prime can be obtained using only
natural-number arithmetic. No logarithm comparisons are required. -/
namespace E1189.Envelope
open Finset Layers
set_option maxHeartbeats 2000000

variable {n r p : ℕ} {ps : List ℕ}

theorem information_cons (hp : p ∈ primes n) (ps : List ℕ) :
    information n (p::ps) = information n ps + profit (ps.count p) := by
  have e (q : ℕ) : Real.log (((p::ps).count q:ℝ)+1) =
      Real.log ((ps.count q:ℝ)+1) + if p = q then profit (ps.count p) else 0 := by
    by_cases eq : p = q
    · subst q
      rw [List.count_cons_self, Nat.cast_succ, if_pos rfl, profit]
      ring
    · rw [List.count_cons_of_ne eq, if_neg eq, add_zero]
  unfold information
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq,if_pos hp]

theorem price_lower (h : Ready n ps) (hl : ps.length ≤ n) (r : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    information n ps + a * ((r:ℝ) - cost ps) ≤ price n r a := by
  have c (q : ℕ) (hq : q ∈ primes n) : Real.log ((ps.count q:ℝ)+1) ≤
      a * ↑((q-1)*ps.count q) + surplus n q a := by
    simpa using one_prime n q 1 (ps.count q) (List.count_le_length.trans hl)
      le_rfl (prime_mem.mp hq).1.one_lt a ha
  have b := sum_le_sum c
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum,total_cost h.1] at b
  unfold information price
  linarith only [b]

theorem value_exact (h : Ready n ps) (hp : Best n ps p)
    (hc : cost ps ≤ r) (hr : r ≤ cost ps + (p-1)) (hn : r ≤ n) :
    value n r = information n ps + rate p (ps.count p) * ((r:ℝ)-cost ps) := by
  refine le_antisymm (affine_bound h hp (hc.trans hn) r) ?_
  have : Nonempty {a : ℝ // 0 ≤ a} := ⟨⟨0, le_rfl⟩⟩
  apply le_ciInf
  rintro ⟨a,ha⟩
  change _ ≤ price n r a
  have low := price_lower h ((count_le_cost h.1).trans (hc.trans hn)) r ha
  rcases hc.eq_or_lt with eq|lt
  · simpa [eq] using low
  rcases le_total (rate p (ps.count p)) a with left|right
  · refine le_trans (add_le_add le_rfl ?_) low
    exact mul_le_mul_of_nonneg_right left (sub_nonneg.mpr (by exact_mod_cast hc))
  have len : (p::ps).length ≤ n := by
    have := count_le_cost h.1
    rw [List.length_cons]
    omega
  have hi := price_lower (advance h hp) len r ha
  rw [information_cons hp.1, cost, Nat.cast_add] at hi
  have above : (r:ℝ) - (↑(cost ps) + ↑(p-1)) ≤ 0 :=
    sub_nonpos.mpr (by exact_mod_cast hr)
  have l := mul_le_mul_of_nonpos_right right above
  have pp := (prime_mem.mp hp.1).1.two_le
  have e : rate p (ps.count p) * (↑(p-1):ℝ) = profit (ps.count p) :=
    div_mul_cancel₀ _ (by exact_mod_cast (show p-1 ≠ 0 by omega))
  linarith only [hi,l,e]

/-- Integer comparison of marginal rates at the two next digits. -/
def compareRates (ps : List ℕ) (p q : ℕ) : Bool :=
  decide ((ps.count p+2)^(q-1) * (ps.count q+1)^(p-1) ≤
    (ps.count q+2)^(p-1) * (ps.count p+1)^(q-1))

theorem compareRates_spec (ps : List ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    compareRates ps p q = true ↔ rate p (ps.count p) ≤ rate q (ps.count q) := by
  have pp := hp.two_le
  have pq := hq.two_le
  have pn : 0 < (↑(p-1):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have qn : 0 < (↑(q-1):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  unfold compareRates rate profit
  rw [decide_eq_true_eq,div_le_div_iff₀ pn qn]
  have b : ∀ (i j x y : ℕ), (i+2)^x * (j+1)^y ≤ (j+2)^y * (i+1)^x ↔
      (Real.log ((i:ℝ)+1+1) - Real.log ((i:ℝ)+1)) * x ≤
      (Real.log ((j:ℝ)+1+1) - Real.log ((j:ℝ)+1)) * y := by
    intro i j x y
    rw [← Nat.cast_le (α:=ℝ), ← Real.log_le_log_iff (by positivity) (by positivity)]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,add_assoc (i:ℝ),add_assoc (j:ℝ),
      one_add_one_eq_two]
    constructor <;> intro c <;> linarith only [c]
  exact b _ _ _ _

def candidates (n : ℕ) (ps : List ℕ) : Finset ℕ :=
  (primes n).filter (fun p => ∀ q ∈ primes n, compareRates ps q p)

theorem candidates_spec (n : ℕ) (ps : List ℕ) (p : ℕ) :
    p ∈ candidates n ps ↔ Best n ps p := by
  simp only [candidates,mem_filter,Best]
  exact and_congr_right fun hp => forall_congr' fun q => forall_congr' fun hq =>
    compareRates_spec ps (prime_mem.mp hq).1 (prime_mem.mp hp).1

theorem hasCandidate (hn : 2 ≤ n) (ps : List ℕ) : (candidates n ps).Nonempty := by
  obtain ⟨p,hp⟩ := next_exists hn ps
  exact ⟨p,(candidates_spec _ _ _).mpr hp⟩

def nextPrime (n : ℕ) (ps : List ℕ) : ℕ :=
  if hn : 2 ≤ n then (candidates n ps).min' (hasCandidate hn ps) else 0

theorem nextPrime_best (hn : 2 ≤ n) (ps : List ℕ) :
    Best n ps (nextPrime n ps) := by
  apply (candidates_spec _ _ _).mp
  rw [nextPrime,dif_pos hn]
  exact min'_mem _ _

/-- All fully purchased layers at each integer budget, newest first. -/
def greedy (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 =>
    let ps := greedy n r
    let p := nextPrime n ps
    if cost ps + (p-1) ≤ r+1 then p::ps else ps

theorem greedy_spec (hn : 2 ≤ n) (r : ℕ) :
    Ready n (greedy n r) ∧ cost (greedy n r) ≤ r ∧
      r < cost (greedy n r) + (nextPrime n (greedy n r)-1) := by
  induction r with
  | zero =>
    have p := (prime_mem.mp (nextPrime_best hn []).1).1.two_le
    exact ⟨ready_empty n,le_rfl, by rw [greedy,cost]; omega⟩
  | succ r ih =>
    let ps := greedy n r
    let p := nextPrime n ps
    obtain ⟨h,lo,hi⟩ := ih
    change Ready n ps at h
    change cost ps ≤ r at lo
    change r < cost ps + (p-1) at hi
    simp only [greedy]
    split
    · have pn := (prime_mem.mp (nextPrime_best hn (p::ps)).1).1.two_le
      refine ⟨advance h (nextPrime_best hn ps), ?_, ?_⟩
      · rw [cost]
        assumption
      change r+1 < cost (p::ps) + (nextPrime n (p::ps)-1)
      rw [cost]
      omega
    · exact ⟨h,lo.trans r.le_succ, lt_of_not_ge (by assumption)⟩

/-- Exact formula via the integer-only greedy algorithm. -/
theorem value_formula (hn : 2 ≤ n) (hr : r ≤ n) :
    value n r =
      let ps := greedy n r
      let p := nextPrime n ps
      information n ps + rate p (ps.count p) * ((r:ℝ)-cost ps) := by
  obtain ⟨h,lo,hi⟩ := greedy_spec hn r
  exact value_exact h (nextPrime_best hn _) lo hi.le hr

#print axioms value_formula
end E1189.Envelope
