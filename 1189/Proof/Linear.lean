import FactBound

/-!
# An elementary linear bound

For r ≥ 2 and k ≥ max(26, r^(2r)) the least possible largest modulus x satisfies
2r(k+4) ≤ (r+7)x. In particular any constant strictly below two works
for all sufficiently large k. All comparisons use natural numbers.
-/
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 3000000

theorem lowerFactorial {r n : ℕ} (hr : 2 ≤ r) (hn : 1 < n) (h : r^(2*r) ≤ n) :
    n^((r-1)*(n-n/r)*2) ≤ n.factorial^(2*r) := by
  have hbase : n^(r-1) ≤ (n/r+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    calc
      _ = n^r := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ ≤ (r*(n/r+1))^r := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n (by omega : 0 < r)).le _
      _ ≤ _ := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega : 0 < r) (by omega : r ≤ 2*r)).trans h)
  have hfact : (n/r+1)^(n-n/r) ≤ n.factorial := by
    have f := Nat.factorial_mul_pow_le_factorial (m:=n/r) (n:=n-n/r)
    rw [Nat.add_sub_of_le (Nat.div_le_self n r)] at f
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans f
  rw [Nat.pow_mul, Nat.pow_mul, Nat.mul_comm 2 r, Nat.pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hbase _).trans
    (by rw [Nat.pow_right_comm]; exact Nat.pow_le_pow_left hfact r)) _

theorem scaleBound {r n : ℕ} (h : r^(2*r) ≤ n) :
    (r*n.sqrt)^(2*r) ≤ n^(r+1) := by
  calc
    _ = r^(2*r) * (n.sqrt*n.sqrt)^r := by rw [Nat.mul_pow,← pow_two,← Nat.pow_mul]
    _ ≤ n * n^r := Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.sqrt_le _) _)
    _ = _ := (pow_succ' _ _).symm

theorem upperPower {n r L M : ℕ} (hl : L = r * n.sqrt) (h : r^(2*r) ≤ n) :
    ((L^L)^n * (n^n)^n.sqrt * (n^M)^L)^(2*r) ≤
    n^(((r+3)*n + 2*r*M)*L) := by
  have hscale : L^(2*r) ≤ n^(r+1) := hl.symm ▸ scaleBound h
  calc
    _ = ((L^(2*r))^L)^n * ((n^n)^n.sqrt)^(2*r) * ((n^M)^L)^(2*r) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm (L^L) n, Nat.pow_right_comm L L]
    _ ≤ ((n^(r+1))^L)^n * ((n^n)^n.sqrt)^(2*r) * ((n^M)^L)^(2*r) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hscale L) n))
    _ = _ := by
      simp only [← Nat.pow_mul,← Nat.pow_add]
      congr 1
      rw [hl]
      ring

theorem gapWeight {n r : ℕ} (hr : 2 ≤ r) (hn : 1 < n) (h : r^(2*r) ≤ n) :
    r*n ≤ 7*n + 2*r*(∑ p ∈ largePrimes n,n/p) := by
  let L := r * n.sqrt
  have hpos : 0 < n.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hrp : 0 < r := by omega
  have hsq : r ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right hrp (by omega : 2 ≤ 2*r)).trans h)
  have ht : n.sqrt ≤ L := Nat.le_mul_of_pos_left _ hrp
  have hL : L ≤ n := (Nat.mul_le_mul_right _ hsq).trans (Nat.sqrt_le n)
  let M := ∑ p ∈ largePrimes n,n/p
  have power : n^(((r-1)*(n-n/r)*2)*L) ≤ n^(((r+3)*n + 2*r*M)*L) := by
    rw [Nat.pow_mul]
    refine (Nat.pow_le_pow_left (lowerFactorial hr hn h) L).trans ?_
    rw [Nat.pow_right_comm n.factorial]
    exact (Nat.pow_le_pow_left (factorialBound (by omega) ht hL) (2*r)).trans (upperPower rfl h)
  have e := Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right hn).mp power) (hpos.trans_le ht)
  have div := Nat.mul_div_le n r
  have id : (r-1)*(n-n/r) + (n-n/r) + r*(n/r) = r*n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r),← Nat.mul_add,
      Nat.sub_add_cancel (Nat.div_le_self _ _)]
  rw [Nat.add_mul] at e
  change r*n ≤ 7*n + 2*r*M
  have trunc := Nat.sub_le n (n/r)
  have hm : 0 ≤ n/r := Nat.zero_le _
  omega

theorem linear {k r : ℕ} (hr : 2 ≤ r) (hk : 26 ≤ k) (h : r^(2*r) ≤ k) :
    2*r*(k+4) ≤ (r+7)*leastModulus k := by
  let n := leastModulus k
  have hs : k+1 ≤ n := size_lower (exact_minimum k (by omega)).1
  have bound := gapWeight (n:=n) hr (by omega) (h.trans (by omega))
  have miss : k+4 + (∑ p ∈ largePrimes n,n/p) ≤ n := strengthened k hk
  have e := Nat.mul_le_mul_left (2*r) miss
  rw [Nat.mul_add, Nat.mul_assoc 2 r n] at e
  change 2*r*(k+4) ≤ (r+7)*n
  rw [Nat.add_mul]
  omega

theorem threeHalves {k : ℕ} (hk : 21^42 ≤ k) : 3*(k+4) ≤ 2*leastModulus k := by
  have f := linear (r:=21) (by decide) ((by decide : 26 ≤ 21^42).trans hk) hk
  omega

/-- Quantified liminf statement in integer arithmetic, avoiding real powers. -/
theorem eventually_twice {a b : ℕ} (hlt : a < 2*b) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, a*(k+4) ≤ b*leastModulus k := by
  let r := 7*a + 2
  have hr : 2 ≤ r := by unfold r; omega
  refine ⟨max 26 (r^(2*r)),fun k hk => ?_⟩
  have h := linear hr ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  have scale : (r+7)*a ≤ b*(2*r) := by
    calc
      _ = a*r + 7*a := by ring
      _ ≤ a*r + r := Nat.add_le_add_left (by unfold r; omega) _
      _ = (a+1)*r := by ring
      _ ≤ (2*b)*r := Nat.mul_le_mul_right _ hlt
      _ = b*(2*r) := by ring
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r+7)
  calc
    _ = (r+7)*a*(k+4) := by ring
    _ ≤ b*(2*r)*(k+4) := Nat.mul_le_mul_right _ scale
    _ = b*(2*r*(k+4)) := Nat.mul_assoc _ _ _
    _ ≤ b*((r+7)*leastModulus k) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Retaining the rounding term gives a positive gain already at r=7. -/
theorem fortyNine {k : ℕ} (hk : 7^14 ≤ k) :
    49*(k+4) ≤ 48*leastModulus k := by
  let n := leastModulus k
  have hkn : 26 ≤ k := (by decide : 26 ≤ 7^14).trans hk
  have hs : k+1 ≤ n := size_lower (exact_minimum k (by omega)).1
  have hn : 1 < n := by omega
  have h : 7^(2*7) ≤ n := hk.trans (by omega)
  let L := 7 * n.sqrt
  have hpos : 0 < n.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hsq : 7 ≤ n.sqrt := Nat.le_sqrt.mpr ((by decide : 7*7 ≤ 7^14).trans h)
  have ht : n.sqrt ≤ L := Nat.le_mul_of_pos_left _ (by decide)
  have hL : L ≤ n := (Nat.mul_le_mul_right _ hsq).trans (Nat.sqrt_le n)
  let M := ∑ p ∈ largePrimes n,n/p
  have power : n^(((7-1)*(n-n/7)*2)*L) ≤ n^(((7+3)*n + 2*7*M)*L) := by
    rw [Nat.pow_mul]
    refine (Nat.pow_le_pow_left (lowerFactorial (by decide) hn h) L).trans ?_
    rw [Nat.pow_right_comm n.factorial]
    exact (Nat.pow_le_pow_left (factorialBound (by omega) ht hL) (2*7)).trans (upperPower rfl h)
  have e := Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right hn).mp power) (hpos.trans_le ht)
  have miss : k+4+M ≤ n := strengthened k hkn
  change 49*(k+4) ≤ 48*n
  omega

/-- A single effective coefficient strictly above one, valid even at small k. -/
theorem uniform {k : ℕ} (hk : 5 ≤ k) :
    (7^14+1)*k ≤ 7^14*leastModulus k := by
  by_cases large : 7^14 ≤ k
  · have a := fortyNine large
    omega
  · have a := size_lower (exact_minimum k hk).1
    omega

#print axioms fortyNine
#print axioms uniform
#print axioms eventually_twice
#print axioms gapWeight
#print axioms linear
#print axioms threeHalves
end E1189.FactorialSieve
