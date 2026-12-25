import GreedyTail
import LayerSupply

/-! Rounding the fractional optimum to integer levels.
At each completed level we need r=p-1 distinct divisors out of D.
The elementary estimate below suffices since all three overheads
(discarding one exponent, drawing without replacement, and dividing by
r factorial) are at most n+1 per entry. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000

theorem choose_estimate {V D r n : ℕ} (hv : V ≤ (n+1) * D) (hr : 1 ≤ r)
    (hd : r ≤ D) (hn : r ≤ n+1) :
    V ^ r ≤ ((n+1) ^ 3) ^ r * D.choose r := by
  have aux : D ≤ r * (D+1-r) := by
    have k := Nat.mul_le_mul_left (D-r) hr
    rw [mul_one] at k
    have hd' : D+1-r = D-r+1 := by omega
    rw [hd',Nat.mul_add, Nat.mul_one,Nat.mul_comm r]
    omega
  have hV : V ≤ (n+1)^2 * (D+1-r) := calc
    V ≤ (n+1) * D := hv
    _ ≤ (n+1) * ((n+1) * (D+1-r)) :=
      Nat.mul_le_mul_left _ (aux.trans (Nat.mul_le_mul_right _ hn))
    _ = (n+1)^2 * (D+1-r) := by ring
  have hf := (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hn r)
  have hc := Nat.pow_sub_le_descFactorial D r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hc
  calc
    V ^ r ≤ ((n+1)^2 * (D+1-r)) ^ r := Nat.pow_le_pow_left hV _
    _ = ((n+1)^2)^r * (D+1-r)^r := mul_pow ..
    _ ≤ ((n+1)^2)^r * ((n+1)^r * D.choose r) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hf))
    _ = ((n+1) ^ 3) ^ r * D.choose r := by
      rw [← mul_assoc, ← mul_pow, ← pow_succ]

theorem log_choose_estimate {V D r n : ℕ} (hV : 0 < V) (hv : V ≤ (n+1) * D)
    (hr : 1 ≤ r) (hd : r ≤ D) (hn : r ≤ n+1) :
    (r:ℝ) * Real.log V ≤ Real.log (D.choose r) + r * (3 * Real.log ((n:ℝ)+1)) := by
  have hi := choose_estimate hv hr hd hn
  have hp : 0 < D.choose r := Nat.choose_pos hd
  have c := Real.log_le_log (show (0:ℝ) < (V:ℝ)^r by positivity)
    (show (V:ℝ)^r ≤ (((n:ℝ)+1)^3)^r * (D.choose r:ℝ) by exact_mod_cast hi)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at c
  norm_num at c
  exact c.trans_eq (add_comm _ _)

variable {n : ℕ} {ps : List ℕ} {p : ℕ}

theorem Ready.prime (h : Ready n ps) : ∀ q ∈ ps, q.Prime :=
  fun q hq => (prime_mem.mp (h.1 q hq)).1

theorem layer_gain (h : Ready n ps) (hp : Best n ps p) (hc : cost ps ≤ n) :
    (↑(p-1):ℝ) * information n ps ≤
    Real.log (Nat.choose (layer ps.prod p).card (p-1)) +
      ↑(p-1) * (3 * Real.log ((n:ℝ)+1)) := by
  have hj := (List.count_le_length (a:=p) (l:=ps)).trans ((count_le_cost h.1).trans hc)
  have pp := (prime_mem.mp hp.1).1.two_le
  have pn := (prime_mem.mp hp.1).2
  have hd := enough h.prime (prime_mem.mp hp.1).1 (binary_supply hp)
  have hV : 0 < ∏ q ∈ primes n, (ps.count q+1) :=
    prod_pos fun _ _ => Nat.succ_pos _
  have h' : (∏ q ∈ primes n, (ps.count q+1)) ≤ (n+1) * (layer ps.prod p).card := by
    rw [← divisor_value h.1,← layer_value h.prime (prime_mem.mp hp.1).1,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have c := log_choose_estimate hV h' (by omega) hd (by omega)
  rw [Nat.cast_prod,Real.log_prod (fun _ _ => by positivity)] at c
  simpa only [information,Nat.cast_add,Nat.cast_one] using c

def Packed (n : ℕ) (ps : List ℕ) : Prop :=
  Ready n ps ∧ 0 < product ps ∧
  ∑ r ∈ range (cost ps), value n (r+1) ≤
    Real.log (product ps) + (cost ps:ℝ) * (3 * Real.log ((n:ℝ)+1) + 1)

theorem packed_empty (n : ℕ) : Packed n [] := by
  simp [Packed,ready_empty,product,cost]

theorem pack_step (h : Packed n ps) (hp : Best n ps p) (hc : cost ps ≤ n) :
    Packed n (p::ps) := by
  obtain ⟨h,hpos,harea⟩ := h
  have hchoose := Nat.choose_pos (enough h.prime (prime_mem.mp hp.1).1 (binary_supply hp))
  refine ⟨advance h hp, Nat.mul_pos hpos hchoose, ?_⟩
  rw [cost, product, sum_range_add, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Nat.cast_add]
  have bound : ∑ k ∈ range (p-1), value n (cost ps+k+1) ≤
      ↑(p-1) * (information n ps + 1) := by
    refine (sum_le_sum (g:=fun _ => information n ps + 1) (fun k hk =>
      stage_bound h hp hc _ (by have := mem_range.mp hk; omega))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  linarith only [harea, bound, layer_gain h hp hc]

theorem pack_exists {m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    ∃ ps p, Packed n ps ∧ Best n ps p ∧ cost ps ≤ m ∧ m < cost ps + (p-1) := by
  suffices ∀ (fuel : ℕ) (ps : List ℕ), Packed n ps → cost ps ≤ m → m ≤ cost ps + fuel →
      ∃ qs q, Packed n qs ∧ Best n qs q ∧ cost qs ≤ m ∧ m < cost qs + (q-1) by
    exact this m [] (packed_empty n) (Nat.zero_le _) (by simp [cost])
  intro fuel
  induction fuel with
  | zero =>
    intro ps h hc ht
    obtain ⟨p,hp⟩ := next_exists hn ps
    have := (prime_mem.mp hp.1).1.two_le
    exact ⟨ps,p,h,hp,hc,by omega⟩
  | succ fuel ih =>
    intro ps h hc ht
    obtain ⟨p,hp⟩ := next_exists hn ps
    rcases lt_or_ge m (cost ps + (p-1)) with stop|go
    · exact ⟨ps,p,h,hp,hc,stop⟩
    have := (prime_mem.mp hp.1).1.two_le
    exact ih (p::ps) (pack_step h hp (hc.trans hm)) go (by rw [cost]; omega)

/-- The ordered prime layers give a finite lower bound with explicit
rounding error. The cut-off n may be any natural number ≥ m, to facilitate
using the identical envelope in the upper bound. -/
theorem lower_area {m n : ℕ} (hm : 10 ≤ m) (hn : m ≤ n) :
    ∑ r ∈ range m, value n (r+1) ≤ Real.log (numberOfSets m) +
      (m:ℝ) * (12 * Real.log ((n:ℝ)+1) + 4) := by
  obtain ⟨ps,p,⟨h,hpos,harea⟩,hp,hc,hstop⟩ :=
    pack_exists (show 2 ≤ n by omega) (show m-2 ≤ n by omega)
  have b := padded h.prime (h.three hp hm hn hstop) (show cost ps+2 ≤ m by omega)
  have u := Real.log_le_log (show (0:ℝ) < (product ps:ℝ) by positivity)
    (show (product ps:ℝ) ≤ (numberOfSets m:ℝ) by exact_mod_cast b)
  have hc' : cost ps ≤ m := by omega
  have last := final_area h hp hn hc' hstop
  have z := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  have v := mul_le_mul_of_nonneg_right (show (cost ps:ℝ) ≤ m by exact_mod_cast hc')
    (show 0 ≤ 3 * Real.log ((n:ℝ)+1) + 1 by positivity)
  linarith only [harea,last,u,v]

#print axioms lower_area
end
end E1189.Envelope
