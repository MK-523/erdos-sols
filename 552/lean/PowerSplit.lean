import Init

namespace E552.Gap

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

def IsPrimePower (n : Nat) : Prop := ∃ p e : Nat, Prime p ∧ n = p^e

private theorem base_dvd_factor {p a b e : Nat} (hp : Prime p)
    (ha : 1 < a) (h : a * b = p ^ e) : p ∣ a := by
  have hp2 := hp.1
  induction e generalizing b with
  | zero =>
    have h1 : a ∣ 1 := ⟨b, by simpa using h.symm⟩
    have := Nat.dvd_one.mp h1
    omega
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (p ^ e)] at h
    rcases hp.2 a b ⟨p ^ e, h⟩ with hpa | ⟨t, ht⟩
    · exact hpa
    · rw [ht, ← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_assoc] at h
      exact ih (Nat.mul_left_cancel (by omega : 0 < p) h)

theorem split_bad {n b : Nat} (hb : 1 < b) (hn : b < n)
    (hd : b^2 ∣ n-b) : ¬ IsPrimePower n := by
  rintro ⟨p, e, hp, he⟩
  obtain ⟨m, hm⟩ := hd
  have hf : b * (1 + b * m) = n := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_two,
        ← hm, Nat.add_sub_of_le (Nat.le_of_lt hn)]
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, Nat.mul_zero] at hm
    omega
  have hbig : 1 < 1 + b * m := by
    have := Nat.mul_pos (by omega : 0 < b) hmpos
    omega
  have hpb := base_dvd_factor hp hb (hf.trans he)
  have hpc := base_dvd_factor hp hbig ((Nat.mul_comm _ b).trans (hf.trans he))
  have h1 := (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd hpb m)).mpr hpc
  have := Nat.dvd_one.mp h1
  have := hp.1
  omega

theorem even_bad {n r : Nat} (he : n % 2 = 0) (h1 : 2^r < n)
    (h2 : n < 2^(r+1)) : ¬ IsPrimePower n := by
  rintro ⟨p, e, hp, hpow⟩
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero he
  have hpd := base_dvd_factor hp (by decide : 1 < 2) (hm.symm.trans hpow)
  have hp2 := Nat.le_of_dvd (by decide : 0 < 2) hpd
  have hp2' := hp.1
  have : p = 2 := by omega
  rw [this] at hpow
  rw [hpow] at h1 h2
  by_cases hl : e ≤ r
  · exact (Nat.not_le_of_lt h1) (Nat.pow_le_pow_right (by decide) hl)
  · exact (Nat.not_le_of_lt h2) (Nat.pow_le_pow_right (by decide) (by omega))

end E552.Gap
