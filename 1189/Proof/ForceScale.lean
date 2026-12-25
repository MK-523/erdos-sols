import ForceRoom
import ForceAxis
import Necessity

/-!
# Explicit room parameters for the exponent 667/1000

If N is the scale and L is a lower bound for the large primes,
the only growth condition required below is L³ ≥ 16000000 N².
The estimates produce the room and maximum-R parameters directly.
-/
namespace E1189.Construct
open Finset
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 4000
set_option maxHeartbeats 1800000

variable {N L : ℕ}

structure Separation (N L : ℕ) : Prop where
  tall : 2000 ≤ L
  cube : 16000000 * N^2 ≤ L^3

namespace Separation
variable (s : Separation N L)
include s

theorem square : 16000000 * (N/L) * (N/L) ≤ L := by
  have pos : 0 < L := lt_of_lt_of_le (by decide) s.tall
  have h := Nat.div_mul_le_self N L
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
  calc
    _ = 16000000 * (((N/L) * L)^2) := by ring
    _ ≤ 16000000 * N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ _ := s.cube.trans (by exact le_of_eq (by ring))

theorem gap : N / L < L := by
  by_contra hn
  have pos := s.tall
  have hi := Nat.mul_le_mul (Nat.mul_le_mul_left 16000000 (Nat.le_of_not_gt hn))
    (by omega : 1 ≤ N / L)
  have h := hi.trans s.square
  omega

theorem area : 4 * (N/L) * N ≤ (L/1000) * (L/1000) := by
  have pos : 0 < L := lt_of_lt_of_le (by decide) s.tall
  have h : L ≤ 2000 * (L/1000) := by have := s.tall; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 4000000) pos)
  calc
    _ = 16000000 * N * (N/L * L) := by ring
    _ ≤ 16000000 * N * N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self N L)
    _ = 16000000 * N ^ 2 := by ring
    _ ≤ L ^ 3 := s.cube
    _ = L * L * L := by ring
    _ ≤ (2000 * (L/1000)) * (2000 * (L/1000)) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = _ := by ring

theorem budget {n : ℕ} (large : L ≤ 4 * n) :
    100 * (L/1000 + (N/L) * (2 * (N/L))) ≤ n := by
  have eq : (N/L) * (2 * (N/L)) = 2 * ((N/L) * (N/L)) := by ring
  rw [eq]
  have h := s.square
  rw [Nat.mul_assoc] at h
  omega

theorem packing {P : Type} {p R : P → ℕ}
    (co : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (large : ∀ i, L ≤ p i)
    (slots : ∀ i, p i * R i ≤ N) :
    Packing p R N (N/L) := by
  refine ⟨co,fun i => s.gap.trans_le (large i),?_,slots⟩
  intro i
  apply (Nat.le_div_iff_mul_le (by have := s.tall; omega : 0 < L)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (large i)).trans (slots i)

omit s in
theorem scale (u : ℕ) (hu : 16000000 ≤ u) : Separation (u^1000) (u^667) := by
  refine ⟨(show 2000 ≤ u by omega).trans (Nat.le_self_pow (by decide : 667 ≠ 0) u),?_⟩
  rw [← pow_mul,← pow_mul]
  exact (Nat.mul_le_mul_right (u^2000) hu).trans (le_of_eq (pow_succ' u 2000).symm)

#print axioms packing
#print axioms scale
end Separation

namespace Data
variable {I P Q : Type} [Fintype P] [Fintype Q] [DecidableEq I] [DecidableEq Q]
  [LinearOrder P] {d : Data I P Q}

/-- A direct way to instantiate all four room inequalities in Bounds.
The trigger map used here is a deterministic round-robin schedule. -/
theorem fromScale {B : P → ℕ} {deg m : ℕ}
    (s : Separation N L)
    (cop : ∀ i j, i ≠ j → (d.p i).Coprime (d.p j))
    (sizes : ∀ i, L ≤ d.p i)
    (slots : ∀ i, d.p i * d.R i ≤ N)
    (wide : ∀ i, L ≤ 4 * d.h i)
    (axis : d.axis = roundAxis d.h)
    (fit : d.Fits)
    (gate : ∀ i, 1 < d.g i)
    (groups : Function.Surjective d.group)
    (concentration : d.MediumBounds B deg m)
    (ordinary : ∀ b, ∃ p, 0 < d.t p b)
    (positive : ∀ p, 0 < d.R p)
    (tester : ∀ p, ∃ q, d.group p ≠ d.group q ∧ ∀ b, d.t q b = 0) :
    d.Bounds ⟨fun _ => L/1000,N/L,B,deg,m⟩ := by
  have pk := s.packing cop sizes slots
  have height := s.tall
  have room : 0 < L/1000 := by omega
  refine ⟨fit,gate,groups,?_,?_,concentration,ordinary,positive,tester,pk.big,
    fun i => pk.margin (s.budget (wide i)), fun _ => room, pk.small room s.area⟩
  · intro i
    have := wide i
    omega
  · rw [axis]
    exact roundAxis_balanced d.h

#print axioms fromScale
end Data
end E1189.Construct

