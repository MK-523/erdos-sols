import PowerSplit

namespace E552.Gap

/-- A natural number above one without a proper nontrivial divisor is prime. -/
private theorem prime_of_no_split {x : Nat} (hx : 1 < x)
    (hn : ¬ ∃ a : Nat, 1 < a ∧ a < x ∧ a ∣ x) : Prime x := by
  refine ⟨hx, ?_⟩
  intro a b hab
  have hd := Nat.gcd_dvd_left x a
  have hp := Nat.gcd_pos_of_pos_left a (by omega : 0 < x)
  have hle := Nat.le_of_dvd (by omega : 0 < x) hd
  by_cases hone : Nat.gcd x a = 1
  · have hc : Nat.Coprime x a := hone
    exact Or.inr (hc.dvd_of_dvd_mul_left hab)
  · have heq : Nat.gcd x a = x := by
      by_cases hlt : Nat.gcd x a < x
      · exact False.elim (hn ⟨Nat.gcd x a, by omega, hlt, hd⟩)
      · omega
    have hda := Nat.gcd_dvd_right x a
    rw [heq] at hda
    exact Or.inl hda

private theorem divisor_odd {a x : Nat} (xo : x % 2 = 1) (ha : a ∣ x) :
    a % 2 = 1 := by
  by_cases he : a % 2 = 0
  · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) ha)
    omega
  · omega

/-- If two factors are both one modulo d, their product is one modulo d. -/
private theorem mul_one_mod {d a b : Nat} (ha : 1 < a) (hb : 1 < b)
    (hda : d ∣ a - 1) (hdb : d ∣ b - 1) : d ∣ a * b - 1 := by
  have hle := Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < a)
  rw [Nat.mul_one] at hle
  have h := Nat.dvd_add (Nat.dvd_mul_left_of_dvd hdb a) hda
  rw [Nat.mul_sub, Nat.mul_one, show a * b - a + (a - 1) = a * b - 1 by omega] at h
  exact h

/-- A failure of the congruence at an odd integer descends to a prime factor. -/
theorem small_divisor {x r : Nat} (xo : x % 2 = 1) (hx : 1 < x)
    (hr : ¬ 2^(r+1) ∣ x-1) :
    ∃ p : Nat, Prime p ∧ p % 2 = 1 ∧ p ∣ x ∧ ¬ 2^(r+1) ∣ p-1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hs : ∃ a : Nat, 1 < a ∧ a < x ∧ a ∣ x
    · obtain ⟨a, ha, hax, hda⟩ := hs
      by_cases hres : 2^(r+1) ∣ a-1
      · obtain ⟨b, hab⟩ := hda
        have hb : 1 < b := by
          by_cases h0 : b = 0
          · rw [h0, Nat.mul_zero] at hab
            omega
          by_cases h1 : b = 1
          · rw [h1, Nat.mul_one] at hab
            omega
          omega
        have hbx : b < x := by
          rw [hab]
          simpa using Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < b)
        have hdb : b ∣ x := ⟨a, hab.trans (Nat.mul_comm _ _)⟩
        have hbres : ¬ 2^(r+1) ∣ b-1 := by
          intro h
          apply hr
          rw [hab]
          exact mul_one_mod ha hb hres h
        obtain ⟨p, hp, po, hd, hpr⟩ := ih b hbx (divisor_odd xo hdb) hb hbres
        exact ⟨p, hp, po, Nat.dvd_trans hd hdb, hpr⟩
      · obtain ⟨p, hp, po, hd, hpr⟩ := ih a hax (divisor_odd xo hda) ha hres
        exact ⟨p, hp, po, Nat.dvd_trans hd hda, hpr⟩
    · exact ⟨x, prime_of_no_split hx hs, xo, Nat.dvd_refl x, hr⟩

end E552.Gap
