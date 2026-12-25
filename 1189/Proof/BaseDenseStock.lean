import BaseDenseProducts
/-! # Uniform stock at integral scales for all multiplier budgets -/
namespace E1189.BaseDense
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase SharpTail
set_option maxHeartbeats 1400000
variable {E P S T : Finset ℕ} {a y x n b r d t j u : ℕ}


/-- This explicit threshold supplies all required primes in the top small-prime band. -/
def scale (d T : ℕ) := max (2*T+1) ((16*(d-1))^(2*(16*(d-1))))

theorem choices (hd : 4 ≤ d) (hb : scale d j ≤ b) (he : E.card ≤ b) :
    b^((d-3)*j) ≤ ((primesAt b (d-1) \ E).card).choose j := by
  obtain ⟨hj,hp⟩ := max_le_iff.mp hb
  have count : b^(d-2) ≤ (primesAt b (d-1)).card :=
    primesAt_card (r:=d-1) (b:=b) (by omega) hp
  let z := b^(d-3)
  have big : b ≤ z := Nat.le_self_pow (by omega : d-3 ≠ 0) b
  have jj : j ≤ j*z := Nat.le_mul_of_pos_right _ (by omega)
  have main : (2*j+1)*z ≤ (primesAt b (d-1)).card := by
    apply (Nat.mul_le_mul_right _ hj).trans
    unfold z
    rw [←pow_succ',show d-3+1=d-2 by omega]
    exact count
  rw [add_mul,one_mul,mul_assoc] at main
  have sub := card_le_card_sdiff_add_card (s:=primesAt b (d-1)) (t:=E)
  rw [pow_mul]
  exact choose_ge_power (by change j*z+j ≤ _;omega)

theorem stock_band (hd : 4 ≤ d) (hb : scale d j ≤ b) (he : E.card ≤ b)
    (hy : b^d ≤ y) (hr : 0 < r) (hx : b^(d*j)*r ≤ x) :
    b^((d-3)*j) ≤ (stockAt (expo y) (ns E y) x r).card := by
  have top : ∀ p ∈ primesAt b (d-1) \ E, p ≤ b^d := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
  have mem : ∀ p ∈ primesAt b (d-1) \ E, p ∈ ns E y := by
    intro p hp
    exact mem_ns.mpr ⟨band_prime (mem_sdiff.mp hp).1,(top _ hp).trans hy,(mem_sdiff.mp hp).2⟩
  apply (choices hd hb he).trans
  exact stock_products mem top hr (by rw [←pow_mul]; exact hx)

theorem stock_bound (hd : 4 ≤ d) (hb : scale d t ≤ b) (he : E.card ≤ b)
    (hy : b^d ≤ y) (hr : 0 < r) (hx : b^t*r ≤ x) :
    b^(t-d-3*(t/d)) ≤ (stockAt (expo y) (ns E y) x r).card := by
  obtain ⟨bt,hp⟩ := max_le_iff.mp hb
  have pos : 0 < b := by omega
  have sm : scale d (t/d) ≤ b :=
    max_le (by have := Nat.div_le_self t d; omega) hp
  have cap : b^(d*(t/d))*r ≤ x :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.mul_div_le _ _))).trans hx
  apply le_trans _ (stock_band hd sm he hy hr cap)
  apply Nat.pow_le_pow_right pos
  rw [Nat.sub_mul]
  have := Nat.mod_add_div t d
  have := Nat.mod_lt t (by omega : 0 < d)
  omega

#print axioms stock_bound
end E1189.BaseDense
