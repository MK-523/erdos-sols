import SharpWeight
import SharpLower
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}


/-- Explicit slack for the rational charge argument. -/
def gapUnit (M : ℕ) : ℚ := 1 / (8*((M:ℚ)+1))
def sigma (M D : ℕ) : ℚ := gapUnit M / ((D:ℚ)+1)

theorem sigma_range (M D : ℕ) : 0 < sigma M D ∧ sigma M D < 1 := by
  unfold sigma gapUnit
  refine ⟨div_pos (div_pos zero_lt_one (by positivity)) (by positivity), (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℚ) D,Nat.cast_nonneg (α:=ℚ) M,
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) (Nat.cast_nonneg (α:=ℚ) M)]

theorem settings (hR : 8*(M+1)^2 ≤ R) {x : ℚ} (hx : 8*((M:ℚ)+1) ≤ x) :
    Settings M R D (sigma M D) (1-gapUnit M) (1/x^5) := by
  have mr := Nat.cast_nonneg (α:=ℚ) M
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have large : 8*((M:ℚ)+1)^2 ≤ R := by exact_mod_cast hR
  have t := sigma_range M D
  have p : 0 < gapUnit M := by unfold gapUnit; exact div_pos zero_lt_one (by positivity)
  have sm : gapUnit M < 1 := by unfold gapUnit; rw [div_lt_iff₀ (by positivity)];linarith
  have xp : 1 ≤ x := by linarith
  have e : 1/x^5 ≤ gapUnit M := by
    unfold gapUnit
    apply one_div_le_one_div_of_le (by positivity)
    exact hx.trans (le_self_pow₀ xp (by decide))
  have m : (M:ℚ)/R ≤ gapUnit M := by
    unfold gapUnit
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [large,mr]
  have id : (M:ℚ)/(M+1) + 8*gapUnit M = 1 := by
    unfold gapUnit
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (8:ℚ) ≠ 0),
      ← add_div,div_self (by positivity)]
  refine ⟨rp,sub_pos.mpr sm,t.1.le,t.2,?_,?_⟩
  · apply sub_le_sub_left
    unfold sigma
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [p]
  · nlinarith only [id, m,e,p,mul_nonneg p.le (show (0:ℚ) ≤ 1/x^5 by
      have : 0 < x := by linarith
      exact div_nonneg zero_le_one (by positivity))]

def rate (N : ℕ → ℕ) (M D j : ℕ) := sigma M D ^ j / (N j:ℚ)

theorem priority {N : ℕ → ℕ} (np : ∀ j, 0 < N j) :
    (∀ j, 0 < rate N M D j) ∧
    ∀ i j, j < i → price N (rate N M D) i ≤ price N (rate N M D) j * sigma M D := by
  have pos := (sigma_range M D).1
  refine ⟨fun j => div_pos (pow_pos pos _) (Nat.cast_pos.mpr (np j)), ?_⟩
  intro i j lt
  have val (j : ℕ) : price N (rate N M D) j = sigma M D ^ j := by
    rw [price,rate,div_mul_cancel₀ _ (Nat.cast_pos.mpr (np j)).ne']
  rw [val,val,← pow_succ]
  exact pow_le_pow_of_le_one pos.le (sigma_range M D).2.le lt

#print axioms settings
#print axioms priority
end E1189.Sharp
