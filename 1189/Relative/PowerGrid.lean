import SampleSize
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# A prime-power modulus for affine sampling

The base prime is chosen on the scale of the number of trials, independent
of the number of candidate ranks. Raise it to the least positive exponent
that accommodates the ranks. Differences of distinct trial indices are
units modulo this prime power, which suffices for pairwise independence.
-/
namespace E1189.Sampling

/-- Least prime at least the requested number of trials. -/
def basePrime (t : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes t)

theorem basePrime_spec (t : ℕ) : t ≤ basePrime t ∧ (basePrime t).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes t)

theorem basePrime_upper (t : ℕ) : basePrime t ≤ 2 * max t 1 := by
  obtain ⟨p, hp, ht, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (max t 1) (by omega)
  exact (Nat.find_min' (Nat.exists_infinite_primes t) (m := p) ⟨by omega, hp⟩).trans hle

/-- The least positive power of the base prime that is at least m. -/
def grid (m t : ℕ) : ℕ :=
  basePrime t ^ (Nat.log (basePrime t) (m - 1) + 1)

theorem grid_le (m t : ℕ) : m ≤ grid m t := by
  have h := Nat.lt_pow_succ_log_self (basePrime_spec t).2.one_lt (m - 1)
  rw [Nat.succ_eq_add_one] at h
  unfold grid
  omega

theorem grid_ge (m t : ℕ) : t ≤ grid m t :=
  (basePrime_spec t).1.trans (Nat.le_self_pow (by omega) _)

theorem grid_pos (m t : ℕ) : 0 < grid m t :=
  pow_pos (basePrime_spec t).2.pos _

theorem grid_upper (m t : ℕ) : grid m t ≤ max m 1 * (2 * max t 1) := by
  rw [grid, pow_succ]
  refine Nat.mul_le_mul ?_ (basePrime_upper t)
  by_cases hm : m - 1 = 0
  · simp [hm]
  · exact (Nat.pow_log_le_self _ hm).trans (by omega)

private theorem unit_of_lt {m t i j : ℕ} (hi : i < t) (hji : j < i) :
    IsUnit ((i : ZMod (grid m t)) - (j : ZMod (grid m t))) := by
  rw [← Nat.cast_sub hji.le, ZMod.isUnit_iff_coprime, grid]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (basePrime_spec t).2.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd (show 0 < i - j by omega) hd
  have := (basePrime_spec t).1
  omega

theorem grid_unit {m t i j : ℕ} (hi : i < t) (hj : j < t) (hne : i ≠ j) :
    IsUnit ((i : ZMod (grid m t)) - (j : ZMod (grid m t))) := by
  rcases lt_or_gt_of_ne hne with h|h
  · simpa only [neg_sub] using (unit_of_lt (m := m) hj h).neg
  · exact unit_of_lt hi h

end E1189.Sampling
