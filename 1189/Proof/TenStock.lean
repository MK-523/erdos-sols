import WideBase
import WidePrimes
namespace E1189.Ten
open Wide
open Finset Construct Construct.Data Construct.Data.WideBase Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u : ℕ} {E : Finset ℕ}

private theorem band_dvd {p r : ℕ} (h : Huge u) (hs : ∀ a ∈ E, a ≤ u^60)
    (lo : 60 ≤ r) (hi : r ≤ 599) (hp : p ∈ band u r) :
    p ∣ Digits.D (expo (u^600)) (ns E (u^600)) := by
  obtain ⟨pr,sub,top⟩ := mem_band.mp hp
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_right h.pos lo) sub
  have le := top.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 600 by omega))
  have mem : p ∈ ns E (u^600) :=
    mem_ns.mpr ⟨pr,le,fun a => lt.not_ge (hs _ a)⟩
  have pos : 0 < expo (u^600) p := Nat.log_pos pr.one_lt
    (le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  exact dvd_trans (dvd_pow_self p pos.ne') (Digits.top_dvd _ mem)

private theorem product_inj (u : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) ↑(band u 598 ×ˢ band u 599) := by
  rintro ⟨p,q⟩ h ⟨a,b⟩ k eq
  change p*q = a*b at eq
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp k
  obtain ⟨pr,_,bound⟩ := mem_band.mp hp
  obtain ⟨pa,_,_⟩ := mem_band.mp ha
  obtain ⟨pb,big,_⟩ := mem_band.mp hb
  change p ≤ u^599 at bound
  change u^599 < b at big
  have dv : p ∣ a*b := eq ▸ dvd_mul_right p q
  have pe : p = a := by
    rcases pr.dvd_mul.mp dv with left | right
    · exact ((Nat.dvd_prime pa).mp left).resolve_left pr.ne_one
    · have pb' : p = b := ((Nat.dvd_prime pb).mp right).resolve_left pr.ne_one
      exact (ne_of_lt (lt_of_le_of_lt bound big) pb').elim
  subst a
  exact Prod.ext rfl (Nat.mul_left_cancel pr.pos eq)

/-- The two disjoint prime bands alone give enough admissible
multipliers for the large auxiliary rows. -/
theorem shortStock (h : Huge u) (hs : ∀ p ∈ E, p ≤ u^60) :
    u^1195 ≤ (Digits.available (expo (u^600)) (ns E (u^600)) (u^1202)).card := by
  have qty : u^1197 ≤ (2000 * (band u 598).card) * (2000 * (band u 599).card) := by
    rw [show 1197 = 598+599 by decide,pow_add]
    exact Nat.mul_le_mul (band_card h (by decide) (by decide))
      (band_card h (by decide) (by decide))
  rw [mul_mul_mul_comm] at qty
  have ab := Bigger h (by decide : 1195 < 1197)
  have card : u^1195 ≤ (band u 598 ×ˢ band u 599).card := by
    rw [card_product]
    omega
  apply card.trans
  refine card_le_card_of_injOn _ ?_ (product_inj u)
  rintro ⟨p,q⟩ v
  obtain ⟨hp,hq⟩ := mem_product.mp v
  obtain ⟨pr,_,lim⟩ := mem_band.mp hp
  obtain ⟨qr,gt,top⟩ := mem_band.mp hq
  change p ≤ u^599 at lim
  change u^599 < q at gt
  have cop := (Nat.coprime_primes pr qr).mpr (ne_of_lt (lt_of_le_of_lt lim gt))
  have le : p*q ≤ u^1202 := by
    apply (Nat.mul_le_mul lim top).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right h.pos (by decide)
  exact Digits.mem_available.mpr ⟨Nat.mul_pos pr.pos qr.pos,le,
    cop.mul_dvd_of_dvd_of_dvd (band_dvd h hs (by decide) (by decide) hp)
      (band_dvd h hs (by decide) (by decide) hq)⟩

private theorem mid_inj (u : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) ↑(band u 566 ×ˢ band u 567) := by
  rintro ⟨p,q⟩ h ⟨a,b⟩ k eq
  change p*q = a*b at eq
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp k
  obtain ⟨pr,_,bound⟩ := mem_band.mp hp
  obtain ⟨pa,_,_⟩ := mem_band.mp ha
  obtain ⟨pb,big,_⟩ := mem_band.mp hb
  change p ≤ u^567 at bound
  change u^567 < b at big
  have dv : p ∣ a*b := eq ▸ dvd_mul_right p q
  have pe : p = a := by
    rcases pr.dvd_mul.mp dv with left | right
    · exact ((Nat.dvd_prime pa).mp left).resolve_left pr.ne_one
    · have pb' : p = b := ((Nat.dvd_prime pb).mp right).resolve_left pr.ne_one
      exact (ne_of_lt (lt_of_le_of_lt bound big) pb').elim
  subst a
  exact Prod.ext rfl (Nat.mul_left_cancel pr.pos eq)

/-- The two disjoint prime bands alone give enough admissible
multipliers for the large auxiliary rows. -/
theorem tallStock (h : Huge u) (hs : ∀ p ∈ E, p ≤ u^60) :
    u^1001 ≤ (Digits.available (expo (u^600)) (ns E (u^600)) (u^1145)).card := by
  have qty : u^1133 ≤ (2000 * (band u 566).card) * (2000 * (band u 567).card) := by
    rw [show 1133 = 566+567 by decide,pow_add]
    exact Nat.mul_le_mul (band_card h (by decide) (by decide))
      (band_card h (by decide) (by decide))
  rw [mul_mul_mul_comm] at qty
  have ab := Bigger h (by decide : 1001 < 1133)
  have card : u^1001 ≤ (band u 566 ×ˢ band u 567).card := by
    rw [card_product]
    omega
  apply card.trans
  refine card_le_card_of_injOn _ ?_ (mid_inj u)
  rintro ⟨p,q⟩ v
  obtain ⟨hp,hq⟩ := mem_product.mp v
  obtain ⟨pr,_,lim⟩ := mem_band.mp hp
  obtain ⟨qr,gt,top⟩ := mem_band.mp hq
  change p ≤ u^567 at lim
  change u^567 < q at gt
  have cop := (Nat.coprime_primes pr qr).mpr (ne_of_lt (lt_of_le_of_lt lim gt))
  have le : p*q ≤ u^1145 := by
    apply (Nat.mul_le_mul lim top).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right h.pos (by decide)
  exact Digits.mem_available.mpr ⟨Nat.mul_pos pr.pos qr.pos,le,
    cop.mul_dvd_of_dvd_of_dvd (band_dvd h hs (by decide) (by decide) hp)
      (band_dvd h hs (by decide) (by decide) hq)⟩

#print axioms shortStock
#print axioms tallStock


theorem baseGrowth {a b : ℕ} (hu : 10^12 ≤ u) (ha : a ≤ u) (hb : 1201 ≤ b) :
    a*(u^600)^2 ≤ u^b := by
  have pos : 0 < u := lt_of_lt_of_le (by decide) hu
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ ha).trans
    ((pow_succ' u (600*2)).symm.le.trans (Nat.pow_le_pow_right pos hb))

theorem minHeight (hu : 10^12 ≤ u) : 2 * (2 * u^600)^2 ≤ u^1203 := by
  rw [mul_pow,← mul_assoc]
  exact baseGrowth hu (le_trans (by decide) hu) (by decide)

theorem startBase (hu : 10^12 ≤ u) (card : E.card ≤ 358)
    (big : ∀ p ∈ E, 100000 ≤ p) :
    Foundation (ns E (u^600)) (expo (u^600)) (2 * u^600) (u^1203) where
  order := order _ _
  primes _ hn := (mem_ns.mp hn).1
  expo := by
    intro n hn
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hn
    exact Nat.log_pos pr.one_lt (sz.trans (Nat.le_mul_of_pos_left _ (by decide)))
  bound := by
    intro n hn
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hn
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt
      (Nat.mul_pos (by decide) (lt_of_lt_of_le pr.pos sz)))
  height := minHeight hu
  enough _ hn := enough card big (mem_ns.mp hn).2.1


end E1189.Ten
