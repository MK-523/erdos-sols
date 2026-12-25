import DenseFactors
import SharpLowerDensity

/-! # Density of admissible factorizations with a common rounded price -/
noncomputable section
namespace E1189.Dense
open Filter SharpTail FactorialSieve
set_option maxHeartbeats 1900000
variable {t b x : ℕ} {s : Scale t} {E : Finset ℕ}

theorem available_estimate (m : Partition s b x) (h : s.At b x)
    (hx : smoothThreshold t ≤ x) (aux : Budget t x (touched x E)) :
    ((1-Real.log 2)-26/t) * x ≤ ((available s m E).card:ℝ) := by
  have hp : 0 < (x:ℝ) := Nat.cast_pos.mpr (by have := h.limit; omega)
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by have := s.tol; omega)
  have bound := (le_div_iff₀ hp).mp (pool_quantitative s.tol hx).1
  have a : (t:ℝ)*(pool x).card ≤ t*((available s m E).card:ℝ)+13*x :=
    by exact_mod_cast available_size m h aux
  apply le_of_mul_le_mul_left _ tp
  have j : (t:ℝ)*(13/t) = 13 := mul_div_cancel₀ 13 tp.ne'
  have k : (t:ℝ)*(26/t) = 26 := mul_div_cancel₀ 26 tp.ne'
  linarith only [a,mul_le_mul_of_nonneg_left bound tp.le,
    congrArg (fun z : ℝ => z*x) j,congrArg (fun z : ℝ => z*x) k]

def Cheap (t : ℕ) (E : Finset ℕ) :=
  ∃ u : ℕ, 0 < u ∧ t*E.card ≤ u ∧ ∀ e ∈ E, u ≤ e

/-- One may require an arbitrary fixed lower threshold for the base.
The same density estimate holds for every admissible auxiliary set and
every medium partition with the prescribed loss bound. -/
theorem dense {ε : ℝ} (he : 0 < ε) :
    ∃ (t : ℕ) (s : Scale t), ∀ u : ℕ, ∀ᶠ x : ℕ in atTop,
      ∃ b : ℕ, u ≤ b ∧ s.At b x ∧ Nonempty (Partition s b x) ∧
        ∀ (m : Partition s b x) (E : Finset ℕ), Cheap t E →
          (1-Real.log 2-ε)*x ≤ ((available s m E).card:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max (26/ε) 2)
  have ⟨small,high⟩ := max_lt_iff.mp ht
  have ht : 2 < t := by exact_mod_cast high
  have bound : 26/(t:ℝ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp small).le
  obtain ⟨s⟩ := scales ht.le
  refine ⟨t,s,fun u => ?_⟩
  filter_upwards [s.eventually_base (max u (4*K₀ s)),eventually_ge_atTop (smoothThreshold t)]
    with x root hx
  obtain ⟨b,big,h⟩ := root
  refine ⟨b,(le_max_left _ _).trans big,h,partition h ((le_max_right _ _).trans big),?_⟩
  rintro m E ⟨v,p,card,low⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left bound _) (Nat.cast_nonneg x)).trans
    (available_estimate m h hx (aux_loss p card low x))

#print axioms dense
end E1189.Dense
