import WideBase
import WidePrimes
namespace E1189.Wide
open Finset Construct Construct.Data Construct.Data.WideBase Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u : ℕ} {E : Finset ℕ}

private theorem band_dvd {p r : ℕ} (h : Huge u) (hs : ∀ a ∈ E, a ≤ u^60)
    (lo : 60 ≤ r) (hi : r ≤ 799) (hp : p ∈ band u r) :
    p ∣ Digits.D (expo (u^800)) (ns E (u^800)) := by
  obtain ⟨pr,sub,top⟩ := mem_band.mp hp
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_right h.pos lo) sub
  have le := top.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 800 by omega))
  have mem : p ∈ ns E (u^800) :=
    mem_ns.mpr ⟨pr,le,fun a => lt.not_ge (hs _ a)⟩
  have pos : 0 < expo (u^800) p := Nat.log_pos pr.one_lt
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
theorem stock (h : Huge u) (hs : ∀ p ∈ E, p ≤ u^60) :
    u^1195 ≤ (Digits.available (expo (u^800)) (ns E (u^800)) (u^1202)).card := by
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
theorem mid_stock (h : Huge u) (hs : ∀ p ∈ E, p ≤ u^60) :
    u^801 ≤ (Digits.available (expo (u^800)) (ns E (u^800)) (u^1145)).card := by
  have qty : u^1133 ≤ (2000 * (band u 566).card) * (2000 * (band u 567).card) := by
    rw [show 1133 = 566+567 by decide,pow_add]
    exact Nat.mul_le_mul (band_card h (by decide) (by decide))
      (band_card h (by decide) (by decide))
  rw [mul_mul_mul_comm] at qty
  have ab := Bigger h (by decide : 801 < 1133)
  have card : u^801 ≤ (band u 566 ×ˢ band u 567).card := by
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

#print axioms stock
#print axioms mid_stock

variable {P : Type} [Fintype P] [LinearOrder P] {d : Data (Fin 17) P Unit}
    {offset : ℕ}

private theorem gate_le (g : ∀ i, d.g i ≤ u^60) : d.F ≤ u^1020 := by
  have le : Fintype.card d.GRow ≤ Fintype.card d.Gate := Fintype.card_subtype_le _
  rw [d.gates_card,Fintype.card_pi] at le
  apply le.trans
  simp only [Fintype.card_fin]
  calc
    (∏ i, d.g i) ≤ ∏ _ : Fin 17, u^60 := prod_le_prod' (fun i _ => g i)
    _ = u^1020 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]

private theorem cross_le (sz : Fintype.card P ≤ u^1193) (R : ∀ i, d.R i = 1) :
    d.crossCount ≤ u^2386 := by
  have le : Fintype.card d.Pair ≤ Fintype.card (P × P) := Fintype.card_subtype_le _
  rw [Fintype.card_prod] at le
  simp only [crossCount,R,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [show 2386 = 1193 + 1193 by decide,pow_add]
  exact le.trans (Nat.mul_le_mul sz sz)

theorem except_cross (h : Huge u) (sz : Fintype.card P ≤ u^1193)
    (g : ∀ i, d.g i ≤ u^60) (sel : ∀ i, d.H i ≤ u^1195)
    (p : ∀ i, d.p i ≤ u^1193) (q : d.q () ≤ u^60) (r : d.r () = 2)
    (t : ∀ i, d.t i () ≤ u^796)
    (base : offset ≤ u^1601) : offset + d.count ≤ u^2387 + d.crossCount := by
  have hg := gate_le g
  have hs : (∑ i, (d.H i - d.J i)) ≤ 17 * u^1195 := by
    have le := sum_le_card_nsmul univ (fun i => d.H i - d.J i) (u^1195)
      (fun i _ => (Nat.sub_le _ _).trans (sel i))
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using le
  have hq : (∑ b, (d.q b - d.r b)) ≤ u^60 := by
    simpa using (Nat.sub_le _ (d.r ())).trans q
  have hp : (∑ a, (d.p a - d.R a)) ≤ u^2386 := by
    have le := sum_le_card_nsmul univ (fun i => d.p i - d.R i) (u^1193)
      (fun i _ => (Nat.sub_le _ _).trans (p i))
    rw [card_univ,smul_eq_mul] at le
    rw [show 2386 = 1193 + 1193 by decide,pow_add]
    exact le.trans (Nat.mul_le_mul_right _ sz)
  have ht : (∑ a, ∑ b, (d.r b - 1) * d.t a b) ≤ u^1989 := by
    have le := sum_le_card_nsmul univ (fun i => d.t i ()) (u^796) (fun i _ => t i)
    rw [card_univ,smul_eq_mul] at le
    rw [show 1989 = 1193 + 796 by decide,pow_add]
    simpa [r] using le.trans (Nat.mul_le_mul_right (u^796) sz)
  have bound (i : ℕ) (hi : i ≤ 2386) := Nat.pow_le_pow_right h.pos hi
  have hg' := hg.trans (bound _ (by decide))
  have hs' := hs.trans (Nat.mul_le_mul_left _ (bound _ (by decide)))
  have hq' := hq.trans (bound _ (by decide))
  have ht' := ht.trans (bound _ (by decide))
  have offset' := base.trans (bound _ (by decide))
  have final := Bigger h (by decide : 2386 < 2387)
  unfold Construct.Data.count
  omega


theorem low (h : Huge u) (sz : Fintype.card P ≤ u^1193)
    (g : ∀ i, d.g i ≤ u^60) (sel : ∀ i, d.H i ≤ u^1195)
    (p : ∀ i, d.p i ≤ u^1193) (q : d.q () ≤ u^60) (r : d.r () = 2)
    (R : ∀ i, d.R i = 1) (t : ∀ i, d.t i () ≤ 1)
    (base : offset ≤ u^1601) : offset + d.count ≤ u^2390 := by
  have t' : ∀ i, d.t i () ≤ u^796 := fun i => (t i).trans (Nat.pow_pos h.pos)
  have a := except_cross h sz g sel p q r t' base
  have b := (cross_le sz R).trans (Nat.pow_le_pow_right h.pos (by decide : 2386 ≤ 2387))
  have scale := Bigger h (by decide : 2387 < 2390)
  omega

#print axioms except_cross
#print axioms low
end E1189.Wide
