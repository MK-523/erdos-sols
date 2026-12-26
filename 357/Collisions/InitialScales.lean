import Coverage
import ScaleSum
import ScaleSize

/-! Quadratically many collisions from finitely many prefix tests,
even when the final density is arbitrarily small. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3700000
variable {S : ℕ → ℕ} {m n K L d s : ℕ}

/-- Only the last term of each dyadic prefix needs an upper bound. -/
theorem prefix_scales (g : Increasing S m n) (fit : 2^s * L ≤ m)
    (div : 2^s ∣ L)
    (small : ∀ j < s, gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L)) :
    2*(s*L*L) ≤ 2*(2*K*L*L) + (collisions S m).card := by
  have h := dyadic_sum_bins (L:=L) (K:=K) (s:=s) (gapAt S)
    (fun j hj => Nat.dvd_trans (Nat.pow_dvd_pow 2 hj.le) div)
  have low : s*L*L ≤ ∑ i ∈ range (2^s * L), allowed S (2*K*L*L) i := by
    apply h
    intro j hj i _ hi
    have incl : 2^(j+1)*L ≤ m := (Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (show 0 < 2 by decide) hj)).trans fit
    have a := g.pos i (hi.trans_le incl)
    refine ⟨by unfold gapAt; omega,?_⟩
    exact (gap_le g (show i ≤ 2^(j+1)*L-1 by omega) ((Nat.sub_lt (Nat.zero_lt_of_lt hi) (by decide : 0 < 1)).trans_le incl)).trans (small j hj)
  have t : s*L*L ≤ ∑ i ∈ range m, allowed S (2*K*L*L) i :=
    low.trans (sum_le_sum_of_subset (range_mono fit))
  exact (Nat.mul_le_mul_left 2 t).trans (coverage g _)

theorem prefix_many (g : Increasing S m n) (fit : 2^(2*K+1)*L ≤ m)
    (div : 2^(2*K+1) ∣ L)
    (small : ∀ j < 2*K+1, gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L)) :
    2*(L*L) ≤ (collisions S m).card := by
  have h := prefix_scales g fit div small
  rw [Nat.add_mul (2*K) 1 L, Nat.one_mul, Nat.add_mul (2*K*L) L L] at h
  omega

/-- Every low-collision list must miss one of the prefix tests at each
admissible scale. The inequality on the gap is strict. -/
theorem sparse_prefix (g : Increasing S m n) (fit : 2^(2*K+1)*L ≤ m)
    (div : 2^(2*K+1) ∣ L) (large : m+1 < 4*(L*L))
    (few : 2*(collisions S m).card ≤ m+1) :
    ∃ j < 2*K+1, K*(2^(j+1)*L) < gapAt S (2^(j+1)*L-1) := by
  by_contra! all
  have := prefix_many g fit div all
  omega

/-- The offset A can depend on the list. At fixed d and K any sublinear
offset eventually satisfies the displayed size constraint. -/
theorem linear_envelope (g : Increasing S m n) (dp : 0 < d) (den : n ≤ d*m)
    (big : 2*d*(2^(2*K+1))^2 ≤ n)
    {A : ℕ} (offset : 2*d*(2^(2*K+1))*A ≤ n)
    (growth : ∀ i < m, gapAt S i ≤ A + (K-1)*(i+1)) (kp : 0 < K) :
    n*n ≤ (2*d*(2^(2*K+1)))^2 * (collisions S m).card := by
  obtain ⟨L,lp,dv,fit,cap⟩ := scale_size dp den big
  have pow : 0 < 2^(2*K+1) := Nat.pow_pos (by decide)
  have al := Nat.le_of_mul_le_mul_left (offset.trans cap)
    (Nat.mul_pos (Nat.mul_pos (by decide) dp) pow)
  apply scale_quadratic cap
  have all (j : ℕ) (hj : j < 2*K+1) :
      gapAt S (2^(j+1)*L-1) ≤ K*(2^(j+1)*L) := by
    have low : L ≤ 2^(j+1)*L := Nat.le_mul_of_pos_left L (Nat.pow_pos (by decide))
    have hi : 2^(j+1)*L ≤ m := (Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (show 0 < 2 by decide) hj)).trans fit
    have pp : 0 < 2^(j+1)*L := lp.trans_le low
    have h := growth (2^(j+1)*L-1) ((Nat.sub_lt pp (by decide : 0 < 1)).trans_le hi)
    rw [Nat.sub_add_cancel pp] at h
    refine h.trans ?_
    have aw := al.trans low
    calc
      _ ≤ 2^(j+1)*L + (K-1)*(2^(j+1)*L) := Nat.add_le_add_right aw _
      _ = _ := by rw [Nat.add_comm, ← Nat.succ_mul, show (K-1).succ = K by omega]
  have := prefix_many g fit dv all
  omega

theorem envelope_half (g : Increasing S m n) (dp : 0 < d) (den : n ≤ d*m)
    (big : (2*d*(2^(2*K+1)))^2 + 1 < n)
    {A : ℕ} (offset : 2*d*(2^(2*K+1))*A ≤ n)
    (growth : ∀ i < m, gapAt S i ≤ A + (K-1)*(i+1)) (kp : 0 < K) :
    m+1 < 2*(collisions S m).card := by
  have sz : 2*d*(2^(2*K+1))^2 ≤ n := by
    have p : 2*d ≤ (2*d)^2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have z := Nat.mul_le_mul_right ((2^(2*K+1))^2) p
    rw [Nat.mul_pow] at big
    omega
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have x := termLower g (i:=m-1) (by omega)
    have y := g.cap (m-1) (by omega)
    omega
  exact quadratic_half mn (linear_envelope g dp den sz offset growth kp) big

#print axioms prefix_scales
#print axioms prefix_many
#print axioms sparse_prefix
#print axioms linear_envelope
#print axioms envelope_half
end Credit357
