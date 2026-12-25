import Envelope
import LayerLower

/-! Ordered lists are read from right to left. Each new digit maximizes
the current profit per unit of budget. This gives an exact affine price
on the corresponding interval by telescoping positive surpluses. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000

def rate (p i : ℕ) : ℝ := profit i / ↑(p-1)
def information (n : ℕ) (ps : List ℕ) : ℝ :=
  ∑ p ∈ primes n, Real.log ((ps.count p:ℝ)+1)
def Ready (n : ℕ) (ps : List ℕ) : Prop :=
  (∀ p ∈ ps, p ∈ primes n) ∧
  ∀ p ∈ primes n, ∀ i < ps.count p, ∀ q ∈ primes n,
    rate q (ps.count q) ≤ rate p i
def Best (n : ℕ) (ps : List ℕ) (p : ℕ) : Prop :=
  p ∈ primes n ∧ ∀ q ∈ primes n, rate q (ps.count q) ≤ rate p (ps.count p)

theorem prime_mem {n p : ℕ} : p ∈ primes n ↔ p.Prime ∧ p ≤ n := by
  simp [primes,and_comm]

theorem profit_pos (j : ℕ) : 0 < profit j :=
  lt_of_lt_of_le (by positivity) (profit_bounds j).1

theorem profit_mono : Antitone profit := by
  intro i j hij
  rcases hij.eq_or_lt with e|hi
  · exact e ▸ le_rfl
  have hc : (i:ℝ) + 1 ≤ j := by exact_mod_cast hi
  exact (profit_bounds j).2.trans ((one_div_le_one_div_of_le
    (by positivity) (add_le_add hc le_rfl)).trans (profit_bounds i).1)

theorem rate_mono (p : ℕ) : Antitone (rate p) :=
  fun _ _ h => div_le_div_of_nonneg_right (profit_mono h) (by positivity)

theorem ready_empty (n : ℕ) : Ready n [] := by simp [Ready]

theorem next_exists {n : ℕ} (hn : 2 ≤ n) (ps : List ℕ) : ∃ p, Best n ps p := by
  have h : (primes n).Nonempty := ⟨2,prime_mem.mpr ⟨Nat.prime_two,hn⟩⟩
  exact exists_max_image (primes n) (fun p => rate p (ps.count p)) h

variable {n : ℕ} {ps : List ℕ} {p : ℕ}

theorem advance (h : Ready n ps) (hp : Best n ps p) : Ready n (p::ps) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hu
    · exact hp.1
    exact h.1 q hu
  intro q hq i hi r hr
  have cmp : ps.count r ≤ (p::ps).count r := by rw [List.count_cons]; omega
  refine (rate_mono _ cmp).trans ?_
  by_cases old : i < ps.count q
  · exact h.2 q hq i old r hr
  have eq : p = q := by
    by_contra neq
    rw [List.count_cons_of_ne neq] at hi
    omega
  subst q
  rw [List.count_cons_self] at hi
  rw [show i = ps.count p by omega]
  exact hp.2 r hr

theorem Best.earlier (hp : Best n ps p) :
    ∀ q < p, q.Prime → q ∈ ps := by
  intro q hq prime
  by_contra hn
  have H := hp.2 q (prime_mem.mpr ⟨prime,hq.le.trans (prime_mem.mp hp.1).2⟩)
  rw [List.count_eq_zero_of_not_mem hn] at H
  have l := (rate_mono p (Nat.zero_le (ps.count p)))
  have lt : rate p 0 < rate q 0 := by
    have := prime.two_le
    exact div_lt_div_of_pos_left (profit_pos 0)
      (by exact_mod_cast (show 0 < q-1 by omega))
      (by exact_mod_cast (show q-1 < p-1 by omega))
  exact lt.not_ge (H.trans l)

theorem total_cost (h : ∀ q ∈ ps, q ∈ primes n) :
    ∑ q ∈ primes n, (q-1) * ps.count q = cost ps := by
  induction ps with
  | nil => simp [cost]
  | cons p ps ih =>
    rw [cost, ← ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have hp := h p (List.mem_cons_self ..)
    have u (q) : (q-1) * (p::ps).count q =
        (q-1) * ps.count q + if p = q then q-1 else 0 := by
      by_cases eq : p = q
      · subst q; simp [Nat.mul_add]
      · rw [List.count_cons_of_ne eq, if_neg eq, Nat.add_zero]
    simp_rw [u]
    rw [sum_add_distrib,sum_ite_eq,if_pos hp]

theorem count_le_cost (h : ∀ q ∈ ps, q ∈ primes n) :
    ps.length ≤ cost ps := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have := (prime_mem.mp (h p (List.mem_cons_self ..))).1.two_le
    have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,cost]
    omega

theorem profit_sum (h : Ready n ps) (hp : Best n ps p) (hcost : cost ps ≤ n)
    (q : ℕ) (hq : q ∈ primes n) :
    surplus n q (rate p (ps.count p)) =
    Real.log ((ps.count q:ℝ)+1) - rate p (ps.count p) * ↑((q-1) * ps.count q) := by
  let a := rate p (ps.count p)
  have qpos : (0:ℝ) < ↑(q-1) := by
    have := (prime_mem.mp hq).1.two_le
    exact_mod_cast (show 0 < q-1 by omega)
  have hk := (List.count_le_length (a:=q) (l:=ps)).trans ((count_le_cost h.1).trans hcost)
  let f (i : ℕ) := max (profit i - a * ↑(q-1)) 0
  have e : surplus n q a = ∑ i ∈ range (ps.count q), f i := by
    apply Eq.symm
    apply sum_subset (range_mono hk)
    intro i hi hn
    have g : ps.count q ≤ i := le_of_not_gt (fun l => hn (mem_range.mpr l))
    have low : rate q i ≤ a := (rate_mono _ g).trans (hp.2 _ hq)
    exact max_eq_right (sub_nonpos.mpr ((div_le_iff₀ qpos).mp low))
  rw [e]
  have e' : ∑ i ∈ range (ps.count q), f i =
      ∑ i ∈ range (ps.count q), (profit i - a * ↑(q-1)) := by
    apply sum_congr rfl
    intro i hi
    have l : a ≤ rate q i := h.2 q hq i (mem_range.mp hi) p hp.1
    exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀ qpos).mp l))
  rw [e',sum_sub_distrib,profits,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  unfold a
  ring

theorem affine_bound (h : Ready n ps) (hp : Best n ps p) (hcost : cost ps ≤ n) (r : ℕ) :
    value n r ≤ information n ps + rate p (ps.count p) * ((r:ℝ)-cost ps) := by
  have hnp : 0 ≤ rate p (ps.count p) :=
    div_nonneg (profit_pos _).le (Nat.cast_nonneg _)
  refine (value_le_price n r hnp).trans ?_
  unfold price
  rw [sum_congr rfl (profit_sum h hp hcost),sum_sub_distrib,← mul_sum,← Nat.cast_sum,total_cost h.1]
  unfold information
  exact le_of_eq (by ring)

theorem stage_bound (h : Ready n ps) (hp : Best n ps p) (hcost : cost ps ≤ n)
    (r : ℕ) (hr : r ≤ cost ps + (p-1)) :
    value n r ≤ information n ps + 1 := by
  have pp := (prime_mem.mp hp.1).1.two_le
  have hnp : 0 < (↑(p-1):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have l : (r:ℝ)-cost ps ≤ ↑(p-1) := sub_le_iff_le_add'.mpr (by exact_mod_cast hr)
  refine (affine_bound h hp hcost r).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left l
    (div_nonneg (profit_pos _).le hnp.le)).trans ?_
  rw [div_mul_cancel₀ _ hnp.ne']
  exact (profit_bounds _).2.trans (div_le_self (by norm_num) (by simp))

#print axioms stage_bound
end
end E1189.Envelope
