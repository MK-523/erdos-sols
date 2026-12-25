import SharpLowerBuckets

namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 2000000
variable {b i r n p y : ℕ}

theorem reverse_abel {r n : ℕ} (c : ℕ → ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ r+1 →
      (∑ j ∈ Icc 1 i, (r+j)*c j) ≤ (i+5)*n) :
    (↑(∑ j ∈ Icc 1 (r+1), c j):ℚ) ≤
      (harmonicBlock r + 6/((r:ℚ)+1)) * n := by
  let s := fun i : ℕ => (((i+5)*n : ℕ) : ℚ) - ↑(∑ j ∈ Icc 1 i, (r+j)*c j)
  let g := fun j : ℕ => -(c j:ℚ)
  have pos (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r+1) : 0 ≤ s i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (h i hi hir))
  have step (i : ℕ) : -(n:ℚ) + s (i+1) = s i + ((r:ℚ) + ↑(i+1)) * g (i+1) := by
    unfold s g
    rw [sum_Icc_succ_top (by omega : 1 ≤ i+1)]
    push_cast
    ring
  have at0 : s 0 = 5*(n:ℚ) := by simp [s]
  have sumg : (∑ j ∈ Icc 1 (r+1), g j) = -(↑(∑ j ∈ Icc 1 (r+1), c j):ℚ) := by
    simp [g]
  have u := Harmonic.partial_bound (r:=r) (-(n:ℚ)) g s step pos
  rw [at0,sumg] at u
  have l := (le_add_of_nonneg_right (div_nonneg (pos (r+1) (by omega) le_rfl)
     (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans u
  rw [sum_Icc_succ_top (by omega : 1 ≤ r+1)] at l
  have eq : (∑ j ∈ Icc 1 r, -(n:ℚ)/((r:ℚ)+j)) = -(n:ℚ)*harmonicBlock r := by
    rw [harmonicBlock,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [eq, neg_div, Nat.cast_add, Nat.cast_one] at l
  have e : (n:ℚ) / (r + ((r:ℚ)+1)) ≤ n / ((r:ℚ)+1) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have m : (5*(n:ℚ))/((r:ℚ)+1) + n / ((r:ℚ)+1) = (6 / ((r:ℚ)+1))*n := by ring
  linarith only [l,e,m]

theorem bucket_complete (hb : 2 ≤ b) (hn : b^(2*r) ≤ n)
    (hi : n ≤ b^(2*r+1)) :
    (∑ j ∈ Icc 1 (r+1), bucket n b r j) = ∑ p ∈ largePrimes n,n/p := by
  unfold bucket
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨le,pr,gt⟩ := mem_filter.mp hp
  have sq : b^r ≤ n.sqrt :=
    Nat.le_sqrt.mpr (by rw [←pow_two,←pow_mul,Nat.mul_comm r];exact hn)
  have lt : b^r < p := sq.trans_lt (Nat.sqrt_lt.mpr gt)
  have low : r < depth b r p :=
    Nat.lt_of_not_ge (fun h => lt.not_ge ((depth_le_iff r r hb pr.one_lt).mp h))
  have high := (depth_le_iff r (2*r+1) hb pr.one_lt).mpr
    ((Nat.le_of_lt_succ (mem_range.mp le)).trans hi)
  have mem : band b r p ∈ Icc 1 (r+1) := by
    rw [mem_Icc]
    unfold depth at low high
    unfold band
    omega
  rw [sum_ite_eq (Icc 1 (r+1)) (band b r p) (fun _ => n/p),if_pos mem]

theorem sieve_upper (hr : 2 ≤ r) {s : ℕ} (hs : 2*r+1 ≤ s)
    (hn : threshold r s ≤ n) :
    (↑(∑ p ∈ largePrimes n,n/p):ℚ) ≤
      (harmonicBlock r + 6/((r:ℚ)+1))*n := by
  obtain ⟨b,hb,hsb,lb,_,top⟩ := Root.approx (s:=s) (r:=r) (n:=n)
    (by omega) (by omega) ((le_max_right _ _).trans hn)
  have sb : s ≤ b := (Nat.le_self_pow (by omega : 2*s ≠ 0) s).trans hsb
  have high : n ≤ b^(2*r+1) := by
    rw [pow_succ']
    exact (Nat.le_mul_of_pos_left n (by omega : 0 < s-1)).trans
      (top.trans (Nat.mul_le_mul_right _ sb))
  rw [←bucket_complete hb lb high]
  exact reverse_abel _ (fun _ _ lim => weighted_upper hr (by omega) lb lim)

#print axioms sieve_upper
end E1189.FactorialSieve
