import TenPairFrame

/-! # Supply and multiplicity slack in cross and mixed rows -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits FactorialSieve
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2000000
variable {u z n j : ℕ} {E : Finset ℕ}
variable {x r d p q a b : ℕ}

theorem crossSlack (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x) (p q : Big u) :
    topR p * topR q + slack (topR p * topR q) ≤
    (stockAt (WideBase.expo (u^600)) (WideBase.ns E (u^600)) x (p.val*q.val)).card := by
  have a := prime_range h p
  have b := prime_range h q
  have low (t : Big u) : u^900 ≤ u^100*t.val := by
    have e := (prime_range h t).2.1
    exact (show u^900 ≤ u^100*u^802 by
      rw [← pow_add]
      exact Nat.pow_le_pow_right h.pos (by decide)).trans (Nat.mul_le_mul_left _ e.le)
  have val := bothPrices h big card hx a.1 b.1 a.2.2 b.2.2 rfl (low p) (low q)
  unfold topR slack
  unfold pairStock at val
  omega

theorem mixSlack (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x) (p : Big u) (q : Mid u) :
    topT p (some q) * depthQ (some q) + slack (topT p (some q) * depthQ (some q)) ≤
    (stockAt (WideBase.expo (u^600)) (WideBase.ns E (u^600)) x (p.val*q.val)).card := by
  have a := prime_range h p
  have b := q_range q
  have bmax := b.2.2.trans (Nat.pow_le_pow_right h.pos (by decide : 800 ≤ 1193))
  simp only [topT,depthQ,slack]
  split
  · next hh =>
    have lo₁ : u^1100 ≤ u^100*p.val :=
      (show u^1100 ≤ u^100*u^1002 by
        rw [← pow_add]
        exact Nat.pow_le_pow_right h.pos (by decide)).trans (Nat.mul_le_mul_left _ hh.le)
    have lo₂ : u^700 ≤ u^100*q.val :=
      (show u^700 ≤ u^100*u^600 by rw [← pow_add]).trans (Nat.mul_le_mul_left _ b.2.1.le)
    have val := bothPrices h big card hx a.1 b.1 a.2.2 bmax rfl lo₁ lo₂
    have inc := Nat.mul_le_mul_left (scaled u 1100 p.val) (sc_pos h 700 bmax b.1.pos)
    rw [Nat.mul_comm _ 10000] at inc
    unfold pairStock at val
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · simp

theorem crossSupply (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x) (p q : Big u) :
    topR p * topR q ≤
    (stockAt (WideBase.expo (u^600)) (WideBase.ns E (u^600)) x (p.val*q.val)).card :=
  (Nat.le_add_right _ _).trans (crossSlack h big card hx p q)

theorem mixSupply (h : Huge u) (big : ∀ p ∈ E,100000 ≤ p)
    (card : E.card ≤ 358) (hx : 101*u^2400 ≤ 400*x) (p : Big u) (q : Mid u) :
    topT p (some q) * depthQ (some q) ≤
    (stockAt (WideBase.expo (u^600)) (WideBase.ns E (u^600)) x (p.val*q.val)).card :=
  (Nat.le_add_right _ _).trans (mixSlack h big card hx p q)

#print axioms crossSupply
#print axioms mixSupply
end E1189.Ten
