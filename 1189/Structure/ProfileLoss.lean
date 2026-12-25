import GreedyScale
/-! Exact dual identity and a finite concentration inequality. A profile
is close to the superlevel set of the chosen rates in the sum of costs
of all digits belonging to exactly one of the two profiles. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000

def expense (n : ℕ) (h : ℕ → ℕ) := ∑ p ∈ primes n, (p-1) * h p
def entropy (n : ℕ) (h : ℕ → ℕ) := ∑ p ∈ primes n, Real.log ((h p:ℝ)+1)

def loss (x : ℝ) (h : ℕ → ℕ) (p j : ℕ) : ℝ :=
  if j < h p then max (↑(p-1) - x * profit j) 0
  else max (x * profit j - ↑(p-1)) 0

def mismatch (x : ℝ) (h : ℕ → ℕ) (p j : ℕ) : ℝ :=
  if (j < h p ↔ (↑(p-1):ℝ) ≤ x * profit j) then 0 else ↑(p-1)

def distance (n : ℕ) (x : ℝ) (h : ℕ → ℕ) : ℝ :=
  ∑ p ∈ primes n, ∑ j ∈ range n, mismatch x h p j

theorem loss_nonneg (x : ℝ) (h : ℕ → ℕ) (p j : ℕ) : 0 ≤ loss x h p j := by
  unfold loss
  split <;> exact le_max_right _ _

theorem price_split {x : ℝ} (hx : 0 < x) (n : ℕ) (h : ℕ → ℕ)
    (p : ℕ) (hp : h p ≤ n) :
    x * surplus n p x⁻¹ =
      (∑ j ∈ range n, loss x h p j) +
      (x * Real.log ((h p:ℝ)+1) - ↑((p-1)*h p)) := by
  have e (j : ℕ) :
      x * max (profit j - x⁻¹ * ↑(p-1)) 0 =
      loss x h p j + if j < h p then x * profit j - ↑(p-1) else 0 := by
    rw [mul_max_of_nonneg _ _ hx.le,mul_sub,mul_inv_cancel_left₀ hx.ne', mul_zero, loss]
    split
    · rcases le_total (x*profit j) (↑(p-1):ℝ) with l|l
      · rw [max_eq_left (sub_nonneg.mpr l), max_eq_right (sub_nonpos.mpr l)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr l), max_eq_left (sub_nonneg.mpr l)]
        ring
    · ring
  have eq : (range n).filter (fun j => j < h p) = range (h p) := by
    ext
    simp only [mem_filter,mem_range]
    omega
  unfold surplus
  rw [mul_sum]
  simp_rw [e]
  rw [sum_add_distrib,← sum_filter,eq,sum_sub_distrib,← mul_sum,profits,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,mul_comm (h p:ℝ)]

theorem profile_identity {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) (h : ℕ → ℕ)
    (hh : ∀ p ∈ primes n, h p ≤ n) :
    critical n r * (value n r - entropy n h) =
      (r:ℝ) - expense n h +
      ∑ p ∈ primes n, ∑ j ∈ range n, loss (critical n r) h p j := by
  have hx := critical_pos hn r
  rw [critical_price hn hr,price,mul_sub,mul_add,mul_inv_cancel_left₀ hx.ne',
    mul_sum, sum_congr rfl (fun p hp => price_split hx n h p (hh p hp)),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  unfold entropy expense
  ring

#print axioms profile_identity

theorem entropy_upper {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) (h : ℕ → ℕ)
    (hh : ∀ p ∈ primes n, h p ≤ n) (hb : expense n h ≤ r) :
    entropy n h ≤ value n r := by
  have he := profile_identity hn hr h hh
  have hpos : 0 ≤ (r:ℝ) - expense n h := sub_nonneg.mpr (by exact_mod_cast hb)
  have hn' := add_nonneg hpos (show 0 ≤ ∑ p ∈ primes n, ∑ j ∈ range n,
      loss (critical n r) h p j from sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => loss_nonneg _ _ _ _)
  rw [← he] at hn'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn' (critical_pos hn _))

def bandCost (ρ y : ℝ) (p : ℕ) : ℝ :=
  if |↑(p-1) - y| < ρ * ↑(p-1) then ↑(p-1) else 0

theorem mismatch_bound (x : ℝ) (h : ℕ → ℕ) (p j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    mismatch x h p j ≤ ρ⁻¹ * loss x h p j + bandCost ρ (x * profit j) p := by
  have nl := mul_nonneg (inv_pos.mpr hρ).le (loss_nonneg x h p j)
  have nb : 0 ≤ bandCost ρ (x * profit j) p := by
    unfold bandCost
    split <;> positivity
  unfold mismatch
  split
  · exact add_nonneg nl nb
  next hne =>
    unfold bandCost
    split
    · exact le_add_of_nonneg_left nl
    next hi =>
      rw [add_zero, inv_mul_eq_div, le_div_iff₀ hρ, mul_comm]
      refine (le_of_not_gt hi).trans ?_
      unfold loss
      split
      next lt =>
        have g := lt_of_not_ge (fun le => hne (iff_of_true lt le))
        rw [abs_of_nonneg (sub_nonneg.mpr g.le)]
        exact le_max_left _ _
      next ge =>
        have l := le_of_not_gt (fun gt => hne (iff_of_false ge (not_le_of_gt gt)))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]
        exact le_max_left _ _

theorem band_bound (n : ℕ) {ρ y : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hy : 0 ≤ y) :
    ∑ p ∈ primes n, bandCost ρ y p ≤ 8 * ρ * y^2 + 2 * y := by
  let S := (primes n).filter (fun p => |(↑(p-1:ℕ):ℝ) - y| < ρ * ↑(p-1))
  have b (p : ℕ) (hp : p ∈ S) : (↑(p-1):ℝ) ≤ 2*y ∧
      y-2*ρ*y ≤ (↑(p-1):ℝ) ∧ (↑(p-1):ℝ) ≤ y+2*ρ*y := by
    obtain ⟨l,u⟩ := abs_lt.mp (mem_filter.mp hp).2
    have c := mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α:=ℝ) (p-1))
    have t : (↑(p-1):ℝ) ≤ 2*y := by linarith
    have := mul_le_mul_of_nonneg_left t hρ.le
    exact ⟨t,by linarith,by linarith⟩
  have card : (S.card:ℝ) ≤ 4*ρ*y + 1 := by
    rcases S.eq_empty_or_nonempty with z|ne
    · rw [z,card_empty,Nat.cast_zero]
      positivity
    let i := S.min' ne
    let k := S.max' ne
    have hi := S.min'_mem ne
    have hk := S.max'_mem ne
    have pi : 2 ≤ i := (prime_mem.mp (mem_filter.mp hi).1).1.two_le
    have pk : 2 ≤ k := (prime_mem.mp (mem_filter.mp hk).1).1.two_le
    have b1 := (b i hi).2.1
    have b2 := (b k hk).2.2
    have sub : S ⊆ Icc i k := fun p hp => mem_Icc.mpr
      ⟨min'_le _ _ hp, le_max' _ _ hp⟩
    have cc := card_le_card sub
    rw [Nat.card_Icc] at cc
    have ik : i ≤ k := min'_le _ _ hk
    have cmp : (S.card:ℝ) + ↑(i-1) ≤ (↑(k-1):ℝ) + 1 := by
      exact_mod_cast (show S.card + (i-1) ≤ (k-1) + 1 by omega)
    linarith only [b1,b2,cmp]
  unfold bandCost
  rw [← sum_filter]
  refine (sum_le_sum (s:=S) (fun p hp => (b p hp).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 2*y)).trans_eq (by ring)

theorem total_band (n : ℕ) {ρ x : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hx : 0 < x) :
    ∑ p ∈ primes n, ∑ j ∈ range n, bandCost ρ (x * profit j) p ≤
      16 * ρ * x^2 + 2 * x * Real.log ((n:ℝ)+1) := by
  rw [sum_comm]
  have b (j : ℕ) : ∑ p ∈ primes n, bandCost ρ (x * profit j) p ≤
      8 * ρ * x^2 * (profit j)^2 + 2 * x * profit j :=
    (band_bound n hρ hρ' (mul_nonneg hx.le (profit_pos j).le)).trans_eq (by ring)
  refine (sum_le_sum (s:=range n) fun j _ => b j).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,profits]
  exact add_le_add ((mul_le_mul_of_nonneg_left (squares n)
    (by positivity : 0 ≤ 8*ρ*x^2)).trans_eq (by ring)) le_rfl

theorem distance_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) (h : ℕ → ℕ)
    (hh : ∀ p ∈ primes n, h p ≤ n) (hb : expense n h ≤ r)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) :
    distance n (critical n r) h ≤
      ρ⁻¹ * (critical n r * (value n r - entropy n h)) +
      (16 * ρ * (critical n r)^2 + 2 * critical n r * Real.log ((n:ℝ)+1)) := by
  let x := critical n r
  have hx := critical_pos hn r
  have he := profile_identity hn hr h hh
  have hpos : 0 ≤ (r:ℝ) - expense n h := sub_nonneg.mpr (by exact_mod_cast hb)
  unfold distance
  refine (sum_le_sum (s:=primes n) (fun p _ => sum_le_sum (s:=range n)
    (fun j _ => mismatch_bound x h p j hρ))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  apply add_le_add _ (total_band n hρ hρ' hx)
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hρ).le
  rw [he]
  exact le_add_of_nonneg_left hpos

#print axioms distance_bound
end
end E1189.Envelope
