import SharpSmallMeanTails

/-! # Reciprocal estimates on an arbitrary geometric prime interval
Both directions use only finite comparisons of factorial valuations.
-/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 2400000
variable {b x y z r i : ℕ}

theorem mass_upper (hr : 2 ≤ r) (hb : r ≤ b) (i : ℕ) :
    mu (band (b^r) (b^(r+i))) ≤ ((i:ℚ)+4)/r := by
  let A := band (b^r) (b^(r+i))
  let Y := b^(r+i+1)
  have bp : 0 < b := by omega
  have rp : (0:ℚ) < r := Nat.cast_pos.mpr (by omega)
  have pY : (0:ℚ) < Y := Nat.cast_pos.mpr (Nat.pow_pos bp)
  have m (p) (hp : p ∈ A) : p.Prime ∧ b^r < p ∧ p ≤ b^(r+i) :=
    ⟨band_prime hp,mem_Ioc.mp (mem_filter.mp hp).1⟩
  have ca : r * A.card ≤ Y := by
    have sub : A ⊆ Icc 1 (b^(r+i)) := fun p hp =>
      mem_Icc.mpr ⟨(m p hp).1.pos,(m p hp).2.2⟩
    have bo : A.card ≤ b^(r+i) := by simpa using card_le_card sub
    exact (Nat.mul_le_mul hb bo).trans (pow_succ' b (r+i)).symm.le
  have wa : r * (∑ p ∈ A,Y/p) ≤ (i+3)*Y := by
    rw [mul_sum]
    apply le_trans _ (FactorialSieve.weighted_cap hr hb rfl A (fun p hp =>
      ⟨(m p hp).1,(m p hp).2.1,(m p hp).2.2.trans (Nat.pow_le_pow_right bp (Nat.le_succ _))⟩))
    apply sum_le_sum
    intro p hp
    apply Nat.mul_le_mul_right
    apply (Nat.le_log_iff_pow_le (show 1 < b by omega) (show p-1 ≠ 0 by
      have := (m p hp).1.one_lt
      omega)).mpr
    have := (m p hp).2.1
    omega
  have w : (r:ℚ)*(↑(∑ p ∈ A,Y/p):ℚ) ≤ ((i:ℚ)+3)*Y := by exact_mod_cast wa
  have c : (r:ℚ)*A.card ≤ Y := by exact_mod_cast ca
  have s : (Y:ℚ)*mu A ≤ (↑(∑ p ∈ A,Y/p):ℚ) + A.card :=
    first_lower Y (fun p hp => (m p hp).1) |>.trans_eq (by rw [first,Nat.cast_sum])
  apply (le_div_iff₀ rp).mpr
  apply le_of_mul_le_mul_left _ pY
  change (Y:ℚ)*(mu A*r) ≤ _
  linarith only [mul_le_mul_of_nonneg_left s rp.le,w,c]

theorem mass_lower (hr : 1 ≤ r) (hi : 1 ≤ i) (hir : i ≤ r)
    (hb : (16*r)^(2*(16*r)) ≤ b) :
    ((i:ℚ)-1/2)/(r+(i:ℚ)) ≤ mu (band (b^r) (b^(r+i))) := by
  let A := band (b^r) (b^(r+i))
  let n := (b^r)^2
  let y := b^(r+i)
  have hb' := (Nat.le_self_pow (by omega : 2*(16*r) ≠ 0) _).trans hb
  have bp : 0 < b := by omega
  have pos : (0:ℚ) < y := Nat.cast_pos.mpr (Nat.pow_pos bp)
  have rp : (0:ℚ) < r := Nat.cast_pos.mpr (by omega)
  have root : n.sqrt = b^r := Nat.sqrt_eq' _
  have yl : y ≤ n := by
    unfold n
    rw [←pow_mul]
    exact Nat.pow_le_pow_right bp (by omega)
  have pref := FactorialSieve.prefixBound (n:=n) (i:=i) (b:=b) (r:=r) (s:=16*r)
    (by omega) hr hi hir (by omega) hb rfl (by omega) yl
  have sub : (n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ y)) ⊆ A := by
    intro p hp
    obtain ⟨m,lo,high⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨root ▸ lo,high⟩,Nat.prime_of_mem_primeFactors m⟩
  have lim : (∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ y,
      FactorialSieve.depth b r p * (y/p)) ≤ (r+i) * ∑ p ∈ A,y/p := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro p hp
    apply Nat.mul_le_mul_right
    exact (FactorialSieve.depth_le_iff r _ (by omega) (band_prime (sub hp)).one_lt).mpr
      (mem_filter.mp hp).2.2
  have pay : 16*r*i*y ≤ 8*r*y + 16*r*((r+i) * ∑ p ∈ A,y/p) :=
    pref.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ lim) _)
  have q : (16:ℚ)*r*i*y ≤ 8*r*y + 16*r*((r+(i:ℚ)) * (↑(∑ p ∈ A,y/p):ℚ)) :=
    by exact_mod_cast pay
  have m : (↑(∑ p ∈ A,y/p):ℚ) ≤ (y:ℚ)*mu A := by
    rw [Nat.cast_sum,mu,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←mul_div_assoc,mul_one]
    exact floor_upper y (band_prime hp).pos
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (mul_pos rp pos)
  change (r:ℚ)*y*((i:ℚ)-1/2) ≤ (r:ℚ)*y*(mu A*(r+(i:ℚ)))
  linarith only [q,mul_le_mul_of_nonneg_left m (by positivity : (0:ℚ) ≤ r*(r+(i:ℚ)))]

#print axioms mass_upper
#print axioms mass_lower
end E1189.SharpTail
