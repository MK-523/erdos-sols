import Init

namespace E552.Gap

theorem pow_even {r : Nat} (hr : 0 < r) : 2^r % 2 = 0 := by
  cases r with
  | zero => omega
  | succ n =>
    rw [Nat.pow_succ]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left _ _)

theorem period_mul {m t : Nat} (h : m ∣ 2^t - 1) (n : Nat) :
    m ∣ 2^(t*n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := Nat.dvd_add (Nat.dvd_mul_left_of_dvd h (2^(t*n))) ih
    have pos := Nat.two_pow_pos (t*n)
    have mono := Nat.mul_le_mul_left (2^(t*n)) (Nat.two_pow_pos t)
    rw [Nat.mul_one] at mono
    rw [Nat.mul_sub, Nat.mul_one] at hd
    rw [Nat.mul_succ, Nat.pow_add]
    rw [show 2^(t*n) * 2^t - 1 =
      2^(t*n) * 2^t - 2^(t*n) + (2^(t*n) - 1) by omega]
    exact hd

theorem simultaneous (period : ∀ {m : Nat}, m % 2 = 1 → 1 < m →
    ∃ t : Nat, 0 < t ∧ m ∣ 2^t-1) (f : Nat → Nat) (c : Nat)
    (good : ∀ i, i ≤ c → i % 2 = 1 → 1 < f i ∧ f i % 2 = 1) :
    ∃ t : Nat, 0 < t ∧ ∀ i, i ≤ c → i % 2 = 1 → (f i)^2 ∣ 2^t-1 := by
  induction c with
  | zero =>
    exact ⟨1,by decide,by intro i hi odd; omega⟩
  | succ c ih =>
    obtain ⟨t,ht,prev⟩ := ih (fun i h => good i (by omega))
    by_cases odd : (c+1)%2 = 1
    · obtain ⟨big,fo⟩ := good (c+1) (Nat.le_refl _) odd
      have odd2 : (f (c+1))^2 % 2 = 1 := by
        rw [Nat.pow_mod,fo,Nat.one_pow]
      have big2 : 1 < (f (c+1))^2 := by
        rw [Nat.pow_two]
        have hl := Nat.mul_le_mul_left (f (c+1)) (show 1 ≤ f (c+1) by omega)
        rw [Nat.mul_one] at hl
        omega
      obtain ⟨v,hv,dv⟩ := period odd2 big2
      refine ⟨t*v,Nat.mul_pos ht hv,?_⟩
      intro i hi io
      by_cases e : i ≤ c
      · exact period_mul (prev i e io) v
      · rw [show i = c+1 by omega, Nat.mul_comm t v]
        exact period_mul dv t
    · refine ⟨t,ht,?_⟩
      intro i hi io
      exact prev i (by omega) io

end E552.Gap
