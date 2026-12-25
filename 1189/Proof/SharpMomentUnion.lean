import SharpMomentPower

/-! # Simultaneous exceptional probabilities -/
noncomputable section
namespace E1189.SharpMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {Q L P : Type} [DecidableEq Q] [Fintype Q]
variable {D N r : ℕ}
variable {W : Q → Type} [∀ q, Fintype (W q)]
namespace Test
variable (T : Test Q L W)

variable {a : Q → ℚ} {f : ∀ q, W q → ℚ}
variable [Fintype P]

def bad (tests : P → Test Q L W) (z : ℚ) :=
  univ.filter fun w => ∃ p, z < (tests p).X w

/-- Markov and a union bound without any assumptions on independence
between different large tuples. -/
theorem union (tests : P → Test Q L W) (ha : ∀ q, 0 ≤ a q)
    (hm : ∀ p, Multiplicity (tests p).labels (tests p).supp N)
    (hw : ∀ p, ∀ i ∈ (tests p).labels, ((tests p).supp i).card ≤ D)
    (hf : ∀ q v, 0 ≤ f q v) (h : ∀ p, (tests p).Fresh a f ∅)
    (r : ℕ) (z : ℚ) (hz : 0 ≤ z) :
    (∑ w ∈ bad tests z, wt f w) * z^r ≤ Fintype.card P * (mass f * B a D N r ^ r) := by
  have nn (w : ∀ q, W q) (p : P) : 0 ≤ wt f w * (tests p).X w ^ r :=
    mul_nonneg (wt_nn hf w) (pow_nonneg ((tests p).X_nn w) _)
  rw [sum_mul]
  calc
    _ ≤ ∑ w ∈ bad tests z, ∑ p, wt f w * (tests p).X w ^ r := by
      apply sum_le_sum
      intro w hw'
      obtain ⟨p,hp⟩ := (mem_filter.mp hw').2
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hp.le r) (wt_nn hf w)).trans
        (single_le_sum (f:= fun p => wt f w * (tests p).X w ^ r)
          (fun p _ => nn w p) (mem_univ p))
    _ ≤ ∑ w, ∑ p, wt f w * (tests p).X w ^ r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => sum_nonneg fun p _ => nn w p
    _ ≤ ∑ _p : P, mass f * B a D N r ^ r := by
      rw [sum_comm]
      exact sum_le_sum fun p _ => (tests p).moment ha (hm p) (hw p) hf (h p) r
    _ = _ := by simp

#print axioms union
end Test
end E1189.SharpMoment
