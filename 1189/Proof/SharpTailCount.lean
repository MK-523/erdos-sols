import SharpTailVariance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Small smooth-part losses, with all endpoints finite

The second moment used here needs no prime number theorem.  In particular
there is no approximation error for pairs in the upper bound, since their
floor counts are bounded in the required direction term by term.
-/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}


def band (A B : ℕ) := (Ioc A B).filter Nat.Prime

def smooth (B n : ℕ) :=
  ∏ p ∈ n.primeFactors with p ≤ B, p ^ n.factorization p

def small (x A B : ℕ) := (Icc 1 x).filter fun n => smooth B n ≤ A

theorem band_prime {p : ℕ} (hp : p ∈ band A B) : Nat.Prime p :=
  (mem_filter.mp hp).2

theorem hits_smooth {n : ℕ} (hn : 0 < n) (hp : p ∈ band A B) (dv : p ∣ n) :
    A < smooth B n := by
  obtain ⟨hr,pr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
  have mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dv,hn.ne'⟩
  have sm : p ^ n.factorization p ∣ smooth B n :=
    dvd_prod_of_mem (fun q => q ^ n.factorization q) (mem_filter.mpr ⟨mem,hb⟩)
  have pos : 0 < smooth B n := prod_pos fun q hq =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos
  have pp := dvd_pow_self p (pr.factorization_pos_of_dvd hn.ne' dv).ne'
  exact ha.trans_le (Nat.le_of_dvd pos (dvd_trans pp sm))

theorem small_subset (x A B : ℕ) : small x A B ⊆ absent x (band A B) := by
  intro n hm
  obtain ⟨hr,le⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hr,fun _ hp dv => le.not_gt (hits_smooth (mem_Icc.mp hr).1 hp dv)⟩

theorem band_bound (x : ℕ) (ne : (band A B).Nonempty) :
    ((absent x (band A B)).card : ℚ) ≤ ((x:ℚ) + 2*(B-A : ℕ)) / mu (band A B) := by
  apply (absence x (fun _ hp => band_prime hp) ne).trans
  have count : (band A B).card ≤ B - A := by
    apply (card_le_card (filter_subset _ _)).trans
    simp
  exact div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (by norm_num)) _) (mu_nn _)

theorem smooth_loss (x : ℕ) (ne : (band A B).Nonempty) :
    ((small x A B).card : ℚ) ≤ ((x:ℚ) + 2*(B-A : ℕ)) / mu (band A B) :=
  (Nat.cast_le.mpr (card_le_card (small_subset x A B))).trans (band_bound x ne)

/-- A convenient form when the interval and the reciprocal mass have
already been estimated. -/
theorem smooth_scaled {η u : ℚ} (hu : 0 < u) (hm : u ≤ mu (band A B))
    (bound : (2:ℚ) * (B-A : ℕ) ≤ η * x) :
    ((small x A B).card : ℚ) ≤ (1+η)*(x:ℚ)/u := by
  have hp := hu.trans_le hm
  have ne : (band A B).Nonempty := by
    by_contra hn
    simp [mu,not_nonempty_iff_eq_empty.mp hn] at hp
  apply (smooth_loss x ne).trans
  apply (div_le_div_iff₀ hp hu).mpr
  apply mul_le_mul _ hm hu.le
  · have : 0 ≤ η*x := le_trans (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) bound
    rw [add_mul,one_mul]
    exact add_nonneg (Nat.cast_nonneg _) this
  · rw [add_mul,one_mul]
    exact add_le_add_right bound _

#print axioms absence
#print axioms smooth_loss
#print axioms smooth_scaled
end E1189.SharpTail
