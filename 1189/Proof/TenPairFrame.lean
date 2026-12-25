import TenSupply
import TenBounds

/-! # Converting exponent and price bounds into available pairs -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {u z n j : ℕ} {E : Finset ℕ}
variable {x r d p q a b : ℕ}

private theorem priceLow (u p a : ℕ) (le : p ≤ u^a) :
    20 * scaled u a p * p ≤ 8 * u^1200 := by
  have val : 20 * scaled u a p ≤ 8 * (u^1200/p) := by
    rw [scaled,if_neg (not_lt_of_ge le)]
    unfold Wide.cap
    omega
  exact (Nat.mul_le_mul_right _ val).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

private theorem priceHigh (u p a : ℕ) :
    20 * scaled u a p * p ≤ 10 * u^1200 := by
  have e := Nat.mul_le_mul_left 10 (sc_mul u a p)
  rwa [← Nat.mul_assoc,← Nat.mul_assoc,show 10*2 = 20 by decide] at e

private theorem joinPrice {l m n t : ℕ}
    (lp : 20 * n * p ≤ l * u^1200) (mp : 20 * t * q ≤ m * u^1200) :
    400 * (n*t) * (p*q) ≤ (l*m) * u^2400 := by
  calc
    _ = (20*n*p)*(20*t*q) := by ring
    _ ≤ _ := Nat.mul_le_mul lp mp
    _ = (l*m) * u^2400 := by
      rw [show (2400:ℕ) = 1200+1200 by decide,pow_add]
      ac_rfl

def pairStock (E : Finset ℕ) (u x r : ℕ) :=
  (stockAt (WideBase.expo (u^600)) (WideBase.ns E (u^600)) x r).card

theorem fromPrice (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x)
    (rpos : 0 < r) (many : 10000 ≤ n)
    (price : 400*n*r ≤ d*u^2400)
    (cls : (d=64 ∧ u^1600 ≤ r) ∨ (d=80 ∧ u^1700 ≤ r) ∨ (d=100 ∧ u^1800 ≤ r)) :
    1004*n ≤ 1000*pairStock E u x r := by
  let t := 101*u^2400/(400*r)
  have rt : t*(400*r) ≤ 101*u^2400 := Nat.div_mul_le_self _ _
  have st : t*r ≤ x := by
    rw [Nat.mul_left_comm] at rt
    omega
  have room : (available (WideBase.expo (u^600)) (WideBase.ns E (u^600)) t).card ≤
      pairStock E u x r := WideRows.stock_le rpos st
  have bound : 101*n < d*(t+1) := by
    have l : 101*u^2400 < (t+1)*(400*r) :=
      (Nat.div_lt_iff_lt_mul (show 0 < 400*r by omega)).mp (Nat.lt_succ_self t)
    have pos : 0 < d := by omega
    apply Nat.lt_of_mul_lt_mul_right (a:=400*r)
    calc
      101*n*(400*r) = 101*(400*n*r) := by ac_rfl
      _ ≤ 101*(d*u^2400) := Nat.mul_le_mul_left _ price
      _ = d*(101*u^2400) := by ac_rfl
      _ < d*((t+1)*(400*r)) := Nat.mul_lt_mul_of_pos_left l pos
      _ = _ := by ac_rfl
  have size (j k : ℕ) (e : j+k=2400) (small : u^k ≤ r) : t ≤ u^j := by
    apply Nat.le_of_mul_le_mul_right _ rpos
    apply le_trans _ (Nat.mul_le_mul_left _ small)
    rw [← Nat.pow_add,e]
    rw [Nat.mul_left_comm] at rt
    omega
  rcases cls with ⟨rfl,lo⟩|⟨rfl,lo⟩|⟨rfl,lo⟩
  · have := smooth h big card (size 800 1600 rfl lo)
    omega
  · have := smoothMid h big card (size 700 1700 rfl lo)
    omega
  · have := WideBase.supply card big (size 600 1800 rfl lo)
    omega

theorem bothPrices (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x)
    (p₀ : p.Prime) (q₀ : q.Prime)
    (hp : p ≤ u^1193) (hq : q ≤ u^1193)
    (ha : a+b=1800) (la : u^a ≤ u^100*p) (lb : u^b ≤ u^100*q) :
    1004*(scaled u a p * scaled u b q) ≤ 1000*pairStock E u x (p*q) := by
  have lo : 10000 ≤ scaled u a p * scaled u b q :=
    (show 10000 ≤ 10000*10000 by decide).trans
      (Nat.mul_le_mul (sc_pos h a hp p₀.pos) (sc_pos h b hq q₀.pos))
  have rp := Nat.mul_pos p₀.pos q₀.pos
  have tot : u^1800 = u^a * u^b := by rw [← pow_add,ha]
  have hp₁ := priceHigh u p a
  have hq₁ := priceHigh u q b
  by_cases high₁ : u^a < p
  · by_cases high₂ : u^b < q
    · exact fromPrice h big card hx rp lo (joinPrice hp₁ hq₁)
        (Or.inr (Or.inr ⟨rfl,tot.le.trans (Nat.mul_le_mul high₁.le high₂.le)⟩))
    · refine fromPrice h big card hx rp lo
        (joinPrice hp₁ (priceLow u q b (le_of_not_gt high₂))) (Or.inr (Or.inl ⟨rfl,?_⟩))
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=100) h.pos)
      rw [← Nat.pow_add,show 100+1700 = 1800 by decide,tot,Nat.mul_left_comm]
      exact Nat.mul_le_mul high₁.le lb
  · have t := priceLow u p a (le_of_not_gt high₁)
    by_cases high₂ : u^b < q
    · refine fromPrice h big card hx rp lo (joinPrice t hq₁) (Or.inr (Or.inl ⟨rfl,?_⟩))
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=100) h.pos)
      rw [← Nat.pow_add,show 100+1700 = 1800 by decide,tot,← Nat.mul_assoc]
      exact Nat.mul_le_mul la high₂.le
    · refine fromPrice h big card hx rp lo (joinPrice t (priceLow u q b (le_of_not_gt high₂)))
        (Or.inl ⟨rfl,?_⟩)
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=200) h.pos)
      rw [← Nat.pow_add,show 200+1600 = 1800 by decide,tot]
      exact (Nat.mul_le_mul la lb).trans_eq
        (by rw [show (200:ℕ) = 100+100 by decide,pow_add]; ac_rfl)

#print axioms bothPrices
end E1189.Ten
