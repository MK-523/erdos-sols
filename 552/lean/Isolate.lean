import PowerSplit
import Periods

namespace E552.Gap

theorem isolate_using (period : ∀ {m : Nat}, m % 2 = 1 → 1 < m →
    ∃ t : Nat, 0 < t ∧ m ∣ 2^t-1) (c L : Nat) :
    ∃ n : Nat, L < n ∧ c < 2^n ∧
      ∀ i : Nat, 1 ≤ i → i ≤ c →
        ¬ IsPrimePower (2^n-i) ∧ ¬ IsPrimePower (2^n+i) := by
  let r := L+c+2
  have large : c+1 < 2^r := by
    have := Nat.lt_two_pow_self (n := r)
    dsimp [r] at *
    omega
  have he := pow_even (r := r) (by dsimp [r]; omega)
  obtain ⟨u,hu,minus⟩ := simultaneous period (fun i => 2^r-i) c
    (by intro i hi hodd; omega)
  obtain ⟨v,hv,plus⟩ := simultaneous period (fun i => 2^r+i) c
    (by intro i hi hodd; omega)
  let n := r+u*v
  have ht := Nat.mul_pos hu hv
  have hrn : r < n := by dsimp [n]; omega
  have hn : L < n := by dsimp [r] at hrn; omega
  have hs := Nat.pow_lt_pow_right (a := 2) (by decide) hrn
  have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (show r ≤ n-1 by omega)
  have hsuc : 2^(n-1+1) = 2^n := by rw [Nat.sub_add_cancel (by omega)]
  have h2n := Nat.pow_succ 2 (n-1)
  have hh := pow_even (r := n) (by omega)
  refine ⟨n,hn,by omega,?_⟩
  intro i hi hci
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · have hs' := Nat.pow_succ 2 n
    constructor
    · exact even_bad (r := n-1) (by omega) (by omega) (by omega)
    · exact even_bad (r := n) (by omega) (by omega) (by omega)
  · have transfer : ∀ b : Nat, b^2 ∣ 2^(u*v) - 1 → b^2 ∣ 2^n - 2^r := by
      intro b div
      have hd := Nat.dvd_trans div (Nat.dvd_mul_left _ (2^r))
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add] at hd
      exact hd
    constructor
    · apply split_bad (b := 2^r-i) (by omega) (by omega)
      rw [show 2^n-i-(2^r-i) = 2^n-2^r by omega]
      exact transfer _ (period_mul (minus i hci odd) v)
    · apply split_bad (b := 2^r+i) (by omega) (by omega)
      rw [show 2^n+i-(2^r+i) = 2^n-2^r by omega]
      apply transfer
      rw [Nat.mul_comm u v]
      exact period_mul (plus i hci odd) u

end E552.Gap
