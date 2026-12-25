import BaseDense
import SharpSmallMeanSupply

/-! # Distinct squarefree products as available multipliers -/
namespace E1189.BaseDense
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase SharpTail
set_option maxHeartbeats 1400000
variable {E P S T : Finset ℕ} {a y x n b r d t j u : ℕ}


theorem prime_product_inj (hs : ∀ p ∈ S, Nat.Prime p) (ht : ∀ p ∈ T, Nat.Prime p)
    (e : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have sub {s t : Finset ℕ} (ps : ∀ p ∈ s, Nat.Prime p) (pt : ∀ p ∈ t, Nat.Prime p)
      (eq : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s ⊆ t := by
    intro p h
    by_contra no
    have cop : p.Coprime (∏ q ∈ t, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (ps p h) (pt q hq)).mpr (by rintro rfl; contradiction)
    have dv : p ∣ ∏ q ∈ t, q := by rw [← eq]; exact dvd_prod_of_mem (fun a => a) h
    exact (ps p h).ne_one (cop.eq_one_of_dvd dv)
  exact Subset.antisymm (sub hs ht e) (sub ht hs e.symm)

theorem product_period (mem : ∀ p ∈ S, p ∈ ns E y) :
    (∏ p ∈ S, p) ∣ D (expo y) (ns E y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨pr,le,_⟩ := mem_ns.mp (mem p (mem_insert_self _ _))
    have tail : ∀ q ∈ S, q ∈ ns E y := fun q hq => mem _ (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes pr (mem_ns.mp (tail _ hq)).1).mpr (by rintro rfl; contradiction)
    have pos : 0 < expo y p := Nat.log_pos pr.one_lt (by omega)
    rw [prod_insert hp]
    exact cop.mul_dvd_of_dvd_of_dvd
      (dvd_trans (dvd_pow_self _ pos.ne') (top_dvd _ (mem p (mem_insert_self _ _)))) (ih tail)

theorem choose_ge_power (size : j*u+j ≤ n+1) : u^j ≤ n.choose j := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos j)
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  apply le_trans _ (Nat.pow_sub_le_descFactorial n j)
  apply (Nat.mul_le_mul_right _ (Nat.factorial_le_pow j)).trans
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem stock_products (hp : ∀ p ∈ P, p ∈ ns E y) (hi : ∀ p ∈ P, p ≤ a)
    (hr : 0 < r) (hx : a^j*r ≤ x) :
    P.card.choose j ≤ (stockAt (expo y) (ns E y) x r).card := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have prime (s : Finset ℕ) (hs : s ∈ P.powersetCard j) :
      ∀ p ∈ s, Nat.Prime p := fun _ h => (mem_ns.mp (hp _ ((mem_powersetCard.mp hs).1 h))).1
  have inj : Set.InjOn f (↑(P.powersetCard j)) := fun s hs t ht eq =>
    prime_product_inj (prime s hs) (prime t ht) eq
  rw [←card_powersetCard,←card_image_of_injOn inj]
  apply card_le_card
  intro n hn
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  apply mem_available.mpr
  refine ⟨prod_pos fun p h => (prime s hs p h).pos,?_,product_period (fun p h => hp p (sub h))⟩
  apply le_trans _ ((Nat.le_div_iff_mul_le hr).mpr hx)
  rw [←sz]
  exact prod_le_pow_card _ (fun p => p) _ (fun p h => hi p (sub h))

#print axioms stock_products
#print axioms choose_ge_power
end E1189.BaseDense
