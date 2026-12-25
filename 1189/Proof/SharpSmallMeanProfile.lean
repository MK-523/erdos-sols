import SharpSmallMeanSupply

/-! # A prime band strictly between fourth and third roots -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 2000000
variable {x b : ℕ}

def bandBase : ℕ := (16*9)^(2*(16*9))
def bandThreshold : ℕ := bandBase^30

theorem band_scale (hx : bandThreshold ≤ x) :
    ∃ b : ℕ, bandBase ≤ b ∧ b^30 ≤ x ∧ x < b^32 := by
  let P := fun i : ℕ => i^30 ≤ x
  let b := Nat.findGreatest P x
  have hbase : bandBase ≤ x := (Nat.le_self_pow (by decide : 30 ≠ 0) _).trans hx
  have low : bandBase ≤ b := Nat.le_findGreatest (P:=P) hbase hx
  have le : b^30 ≤ x := Nat.findGreatest_spec (P:=P) hbase hx
  have lt : x < (b+1)^30 := by
    apply Nat.lt_of_not_ge
    intro contra
    have lim := (Nat.le_self_pow (show 30 ≠ 0 by decide) _).trans contra
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self b) lim contra
  have bp : 2^30 ≤ b := le_trans (b:=bandBase) (by decide +kernel) low
  have b1 : b+1 ≤ b*2 := by omega
  refine ⟨b,low,le,lt.trans_le ((Nat.pow_le_pow_left b1 30).trans ?_)⟩
  rw [mul_pow, show 32 = (30:ℕ)+2 by rfl, pow_add]
  exact Nat.mul_le_mul_left _ (bp.trans (Nat.le_self_pow (by decide) _))

theorem one_band : ∃ N : ℕ, ∀ x ≥ N, ∃ P : Finset ℕ, 1/20 ≤ mu P ∧
    (∀ p ∈ P, p.Prime ∧ x < p^4 ∧ p^3 ≤ x) ∧ (P.card * P.card)^3 ≤ x^2 := by
  refine ⟨bandThreshold,fun x hx => ?_⟩
  obtain ⟨b,hb,lo,hi⟩ := band_scale hx
  have bp : 0 < b := lt_of_lt_of_le (by decide +kernel : 0 < bandBase) hb
  let P := primesAt b 9
  have hP (p) (hp : p ∈ P) : b^9 < p ∧ p ≤ b^10 := mem_Ioc.mp (mem_filter.mp hp).1
  refine ⟨P,?_,?_,?_⟩
  · apply le_trans _ (mass_lower (r:=9) (i:=1) (by decide) le_rfl (by decide) hb)
    norm_num
  · intro p hp
    obtain ⟨l,u⟩ := hP p hp
    refine ⟨band_prime hp,hi.trans_le ?_, (Nat.pow_le_pow_left u 3).trans ?_⟩
    · rw [show 32 = (8:ℕ)*4 by rfl,pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right bp (by decide)).trans l.le) _
    · rw [←pow_mul]
      exact lo
  · have sub : P ⊆ Icc 1 (b^10) := fun p hp =>
      mem_Icc.mpr ⟨(band_prime hp).pos,(hP p hp).2⟩
    have card : P.card ≤ b^10 := by simpa using card_le_card sub
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul card card) 3).trans
    rw [←pow_two,Nat.pow_right_comm,←pow_mul b 10 3]
    exact Nat.pow_le_pow_left lo _

#print axioms one_band
end E1189.SharpTail
