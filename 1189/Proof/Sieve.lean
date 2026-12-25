import Buckets
import Prefix
import Root
import Harmonic

/-!
# A harmonic lower bound without a prime number theorem

For every r ≥ 1, s ≥ 2, and all k at least the explicit threshold,
 k + 4 ≤ (1 - (1/(r+1) + ... + 1/(2r)) + 9/s) * m(k).
The conclusion is over the rationals. Taking a limit of the right
Riemann sums in the accompanying note is the only real analysis.
-/
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 3000000

def harmonicBlock (r : ℕ) : ℚ := ∑ j ∈ Icc 1 r, 1 / ((r:ℚ)+j)
def threshold (r s : ℕ) : ℕ := max 26 ((s^(2*s) + 2*r*s + 2)^(2*r))

theorem sieve {n r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s)
    (hn : (s^(2*s) + 2*r*s + 2)^(2*r) ≤ n) :
    (s:ℚ)*n*harmonicBlock r ≤ 9*n + (s:ℚ)*(↑(∑ p ∈ largePrimes n, n/p) : ℚ) := by
  obtain ⟨b,hb,hb',hN,ht,hm⟩ := Root.approx hs hr hn
  have pieces (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
      s*n*i ≤ 9*r*n + s*(∑ j ∈ Icc 1 i, (r+j)*bucket n b r j) := by
    have lim : b^(r+i) ≤ n := (Nat.pow_le_pow_right
      (by omega : 0 < b) (by omega : r+i ≤ 2*r)).trans hN
    exact combine hb hs hir hN hm (prefixBound hb hr hi hir hs hb' rfl ht lim)
  have h := Harmonic.recover hr (bucket n b r) pieces
  have first : ((↑(9*r*n) : ℚ) / (↑r+1)) ≤ 9*(n:ℚ) := by
    rw [div_le_iff₀ (by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) n]
  have last := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℚ) |>.mpr (bucket_total n b r)) (Nat.cast_nonneg (α:=ℚ) s)
  refine le_trans ?_ (h.trans (add_le_add first last))
  rw [harmonicBlock, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc, mul_one, Nat.cast_mul]

theorem lower_harmonic {k r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s)
    (hk : threshold r s ≤ k) :
    (k:ℚ) + 4 ≤ (1 - harmonicBlock r + 9/(s:ℚ)) * (leastModulus k:ℚ) := by
  let n := leastModulus k
  have h26 : 26 ≤ k := (le_max_left _ _).trans hk
  have hn : k+1 ≤ n := size_lower (exact_minimum k (by omega)).1
  have hw := sieve (n:=n) hr hs ((le_max_right _ _).trans (hk.trans (by omega)))
  have hx : (k:ℚ) + 4 + (↑(∑ p ∈ largePrimes n, n/p) : ℚ) ≤ (n:ℚ) := by
    have g : k+4 + (∑ p ∈ largePrimes n, n/p) ≤ n := strengthened k h26
    exact_mod_cast g
  have ps : (0:ℚ) < s := Nat.cast_pos.mpr (by omega)
  have hp := mul_le_mul_of_nonneg_left hx ps.le
  change (k:ℚ) + 4 ≤ (1 - harmonicBlock r + 9/(s:ℚ)) * (n:ℚ)
  apply le_of_mul_le_mul_left _ ps
  rw [← mul_assoc, mul_add (s:ℚ) (1-harmonicBlock r), mul_div_cancel₀ _ ps.ne']
  linarith

theorem three {k : ℕ} (hk : threshold 16 900 ≤ k) :
    3*(k+4) ≤ leastModulus k := by
  have h := lower_harmonic (r:=16) (s:=900) (by decide) (by decide) hk
  clear hk
  have bound : 1 - harmonicBlock 16 + 9/(900:ℚ) ≤ 1/3 := by decide +kernel
  have w := h.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
  have a : 3*((k:ℚ)+4) ≤ (leastModulus k:ℚ) := by linarith only [w]
  exact_mod_cast a

set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem block360 : 1 - harmonicBlock 360 + 9/(100000:ℚ) ≤ 4/13 := by decide +kernel

theorem thirteen_fourths {k : ℕ} (hk : threshold 360 100000 ≤ k) :
    13*(k+4) ≤ 4*leastModulus k := by
  have h := lower_harmonic (r:=360) (s:=100000) (by decide) (by decide) hk
  clear hk
  have w := h.trans (mul_le_mul_of_nonneg_right block360 (Nat.cast_nonneg _))
  have a : 13*((k:ℚ)+4) ≤ 4*(leastModulus k:ℚ) := by linarith only [w]
  exact_mod_cast a

#print axioms thirteen_fourths
#print axioms three
#print axioms sieve
#print axioms lower_harmonic

end E1189.FactorialSieve

