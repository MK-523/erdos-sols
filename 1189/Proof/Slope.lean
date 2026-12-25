import LogCut
import SimpleHarm

/-! # An explicit lower constant within 3 × 10⁻¹⁰ of the limiting sieve rate -/
namespace E1189.FactorialSieve
open Finset Construct.Data
set_option maxHeartbeats 3500000

def improvedBlock (n : ℕ) : ℚ :=
  harmonicBlock n + 1/(4*(n:ℚ)) - 1/(16*(n:ℚ)^2)

theorem asDifference (n : ℕ) : harmonicBlock n = harmonic (2*n) - harmonic n := by
  have e : Icc 1 n = Ico 1 (n+1) := by ext; simp only [mem_Icc,mem_Ico]; omega
  rw [harmonicBlock,e,sum_Ico_eq_sum_range,Nat.add_sub_cancel,harmonic,harmonic,two_mul,
    sum_range_add,add_sub_cancel_left]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private theorem inc {x : ℚ} (hx : 0 < x) :
    1/(4*x)-1/(16*x^2) ≤ 1/(2*x+1) + 1/(2*x+2) - 1/(x+1) +
      1/(4*(x+1))-1/(16*(x+1)^2) := by
  let D := 16*x^2*(x+1)^2*(2*x+1)
  have hd : 0 < D := by unfold D; positivity
  have cancel (y z : ℚ) (pos : 0 < y) (hy : D = z * y) : 1/y * D = z := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_eq_iff pos.ne').mpr hy
  apply le_of_mul_le_mul_right _ hd
  rw [sub_mul,sub_mul,add_mul,sub_mul,add_mul]
  rw [cancel _ (4*x*(x+1)^2*(2*x+1)) (by positivity : 0 < 4*x) (by unfold D; ring),
      cancel _ ((x+1)^2*(2*x+1)) (by positivity : 0 < 16*x^2) (by unfold D; ring),
      cancel _ (16*x^2*(x+1)^2) (by positivity : 0 < 2*x+1) (by unfold D; ring),
      cancel _ (8*x^2*(x+1)*(2*x+1)) (by positivity : 0 < 2*x+2) (by unfold D; ring),
      cancel _ (16*x^2*(x+1)*(2*x+1)) (by positivity : 0 < x+1) (by unfold D; ring),
      cancel _ (4*x^2*(x+1)*(2*x+1)) (by positivity : 0 < 4*(x+1)) (by unfold D; ring),
      cancel _ (x^2*(2*x+1)) (by positivity : 0 < 16*(x+1)^2) (by unfold D; ring)]
  linarith only

theorem incBlock {n : ℕ} (hn : 1 ≤ n) : improvedBlock n ≤ improvedBlock (n+1) := by
  have step (j : ℕ) : harmonic (j+1) = harmonic j + 1/((j:ℚ)+1) := by
    rw [harmonic,harmonic,sum_range_succ]
  rw [improvedBlock,improvedBlock,asDifference,asDifference,show 2*(n+1)=2*n+1+1 by omega,
    step (2*n+1),step (2*n),step n]
  push_cast
  rw [show 2*(n:ℚ)+1+1=2*(n:ℚ)+2 by ring]
  linarith only [inc (Nat.cast_pos.mpr hn)]

theorem numerical : 1 - 1/(3258891353/1000000000 : ℚ) < improvedBlock 256 := by decide +kernel

theorem explicit_cut : belowLogTwo (1 - 1/(3258891353/1000000000 : ℚ)) := by
  have h := numerical
  obtain ⟨s,hs,he⟩ := small_error (sub_pos.mpr h)
  let r := s+256
  have top : improvedBlock 256 ≤ improvedBlock r := by
    suffices ∀ i : ℕ, improvedBlock 256 ≤ improvedBlock (i+256) from this s
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (incBlock (n:=i+256) (by omega))
  have pos : 0 < (r:ℚ) := Nat.cast_pos.mpr (by omega)
  have minor : (1:ℚ)/(4*r) ≤ 9/(s:ℚ) := by
    apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))).mpr
    have sr : (s:ℚ) ≤ r := by exact_mod_cast (show s ≤ r by omega)
    linarith
  refine ⟨r,by omega,?_⟩
  unfold improvedBlock at top
  have nn : (0:ℚ) ≤ 1/(16*(r:ℚ)^2) := div_nonneg zero_le_one (by positivity)
  unfold improvedBlock at he
  linarith only [he,top,minor,nn]

theorem explicit_lower : ∃ K : ℕ, ∀ k ≥ K,
    (3258891353/1000000000 : ℚ) * ((k:ℚ)+4) ≤ (leastModulus k:ℚ) :=
  eventual_ratio (by norm_num) explicit_cut

#print axioms explicit_lower
end E1189.FactorialSieve
