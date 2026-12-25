import SharpLowerAbel
import LowerNextCount

/-! The extra forbidden powers contribute o(x). -/
namespace E1189.SharpPool
open Finset
set_option maxHeartbeats 2200000
variable {b p x s : ℕ}

theorem small_payment (hp : p.Prime) (lt : p < x.sqrt)
    (hx : x ≤ 2*b^6) (hb : 0 < b) : x / ban x p ≤ 2*b^2 := by
  have pos := hp.pos.trans_le (ban_large x hp)
  by_cases small : p ≤ b^2
  · have lim := ban_gt x hp
    rw [mul_comm] at lim
    have l := (Nat.div_lt_iff_lt_mul pos).mpr lim
    omega
  have bound : p*(p+1) ≤ x :=
    (Nat.mul_le_mul lt.le lt).trans (Nat.sqrt_le x)
  have aux : p ≤ x/(p+1) := (Nat.le_div_iff_mul_le (by omega)).mpr bound
  have logpos := Nat.log_pos hp.one_lt aux
  have high : b^2 * b^2 ≤ ban x p := by
    unfold ban
    refine (Nat.mul_le_mul (Nat.le_of_not_ge small) (Nat.le_of_not_ge small)).trans ?_
    rw [←pow_two]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  exact (Nat.div_le_div_left high (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hb))).trans
    ((Nat.div_le_div_right hx).trans
    (by rw [show 2*b^6 = 2*b^2*(b^2*b^2) by ring, Nat.mul_div_cancel _
        (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hb))]))

theorem loss_compare (hb : 2 ≤ b) (hx : x ≤ 2*b^6) (hs : x.sqrt ≤ 2*b^3) :
    lost x ≤ (∑ p ∈ largePrimes x,x/p) + 6*b^5 := by
  let A := (primes x).filter (fun p => p < x.sqrt)
  let B := (primes x).filter (fun p => x.sqrt < p)
  have eq : B = largePrimes x := by
    ext p
    simp only [B,primes,largePrimes,mem_filter,Nat.sqrt_lt,and_assoc]
  have sm : ∑ p ∈ A,x/ban x p ≤ 4*b^5 := by
    have ct : A.card ≤ 2*b^3 :=
      (card_le_card (show A ⊆ range x.sqrt from fun _ hp => mem_range.mpr
        (mem_filter.mp hp).2)).trans ((card_range _).trans_le hs)
    have bound := sum_le_card_nsmul A (fun p => x/ban x p) (2*b^2)
      (fun p hp => small_payment (mem_primes.mp (mem_filter.mp hp).1).1
        (mem_filter.mp hp).2 hx (by omega))
    rw [smul_eq_mul] at bound
    exact bound.trans ((Nat.mul_le_mul_right _ ct).trans (by ring_nf;exact le_rfl))
  have mid : 2*b^3 ≤ 2*b^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    lost x ≤ ∑ p ∈ primes x, ((if p < x.sqrt then x/ban x p else 0) +
        (if x.sqrt < p then x/p else 0) + (if p = x.sqrt then x.sqrt else 0)) := by
      apply sum_le_sum
      intro p hp
      have pr := (mem_primes.mp hp).1
      rcases lt_trichotomy p x.sqrt with lt|e|gt
      · rw [if_pos lt]; omega
      · rw [if_pos e]
        have lim := ban_gt x pr
        rw [mul_comm] at lim
        have h := (Nat.div_lt_iff_lt_mul (pr.pos.trans_le (ban_large x pr))).mpr lim
        omega
      · rw [if_pos gt]
        have : x / ban x p ≤ x / p := Nat.div_le_div_left (ban_large x pr) pr.pos
        exact le_trans this (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
        sum_ite_eq' (primes x) x.sqrt (fun _ => x.sqrt)]
      rw [←eq]
      change (∑ p ∈ A,x/ban x p) + (∑ p ∈ B,x/p) + _ ≤ _
      split <;> omega

theorem loss_estimate (hs : 2 ≤ s)
    (hx : FactorialSieve.threshold 3 s ≤ x) :
    s*lost x ≤ s*(∑ p ∈ largePrimes x,x/p) + 6*x := by
  obtain ⟨b,hb,hbs,xl,rt,scale⟩ := Root.approx hs (show 1 ≤ 3 by decide) ((le_max_right _ _).trans hx)
  have xh : x ≤ 2*b^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
    apply scale.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have sb := (Nat.le_self_pow (by omega : 2*s ≠ 0) s).trans hbs
  apply (Nat.mul_le_mul_left s (loss_compare hb xh rt)).trans
  rw [Nat.mul_add,Nat.mul_left_comm s 6]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 6
    ((Nat.mul_le_mul_right _ sb).trans ((pow_succ' b 5).symm.le.trans xl))) _

#print axioms loss_estimate
end E1189.SharpPool
