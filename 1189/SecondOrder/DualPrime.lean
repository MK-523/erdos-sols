import Dual
import PrimeDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# The integrated prime kernel

The order of summation over primes and exponent increments can be interchanged
exactly. The resulting kernel is a smoothed prime count. Indices for increments
start at zero.
-/
noncomputable section
namespace E1189.Dual
open Finset
set_option maxHeartbeats 1000000

def mass (ps : Finset ℕ) (u : ℝ) : ℝ :=
  (∑ p ∈ ps, max (u - (↑(p-1 : ℕ) : ℝ)) 0) / u^2

def bank (ps : Finset ℕ) (m : ℕ) (g : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ p ∈ ps, ∑ j ∈ range m, max (g j - a * ↑(p-1 : ℕ)) 0

theorem bank_nn (ps : Finset ℕ) (m : ℕ) (g : ℕ → ℝ) (a : ℝ) :
    0 ≤ bank ps m g a :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => le_max_right _ _))

theorem bank_anti (ps : Finset ℕ) (m : ℕ) (g : ℕ → ℝ) : Antitone (bank ps m g) := by
  intro a b h
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro j _
  exact max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (p-1))) _)

theorem mass_bounds {ps : Finset ℕ} {u : ℝ} (hp : ∀ p ∈ ps, 2 ≤ p)
    (hu : 0 < u) : 0 ≤ mass ps u ∧ mass ps u ≤ 1 := by
  have hn : 0 ≤ ∑ p ∈ ps, max (u - (↑(p-1 : ℕ) : ℝ)) 0 :=
    sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨div_nonneg hn (sq_nonneg _), (div_le_iff₀ (pow_pos hu 2)).mpr ?_⟩
  let P := ps.filter (fun p => (↑(p-1 : ℕ):ℝ) < u)
  have hsub : P ⊆ ps := filter_subset _ _
  have eq : ∑ p ∈ P, max (u - (↑(p-1 : ℕ) : ℝ)) 0 =
      ∑ p ∈ ps, max (u - (↑(p-1 : ℕ) : ℝ)) 0 := by
    refine sum_subset hsub ?_
    intro p h1 h2
    have h3 : u ≤ (↑(p-1 : ℕ) : ℝ) :=
      le_of_not_gt (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
    exact max_eq_right (sub_nonpos.mpr h3)
  rw [← eq]
  have card : (P.card:ℝ) ≤ u := by
    rcases P.eq_empty_or_nonempty with h | h
    · rw [h,card_empty,Nat.cast_zero]
      exact hu.le
    obtain ⟨p,hp',hmax⟩ := exists_max_image P id h
    have sub : P ⊆ Icc 2 p := fun q hq => mem_Icc.mpr ⟨hp q (hsub hq),hmax q hq⟩
    have c := card_le_card sub
    have ci : (Icc 2 p).card = p-1 := by rw [Nat.card_Icc]; omega
    rw [ci] at c
    exact (Nat.cast_le.mpr c).trans (mem_filter.mp hp').2.le
  calc
    _ ≤ ∑ _p ∈ P, u := sum_le_sum fun p _ =>
      max_le (sub_le_self _ (Nat.cast_nonneg _)) hu.le
    _ = (P.card:ℝ)*u := by rw [sum_const,nsmul_eq_mul]
    _ ≤ u*u := mul_le_mul_of_nonneg_right card hu.le
    _ = 1*u^2 := by ring


theorem mass_eq_P {n : ℕ} {u : ℝ} (hu : 0 < u) (hun : u ≤ n) :
    mass ((range (n+1+1)).filter Nat.Prime) u = PrimeKernel.P u := by
  unfold mass PrimeKernel.P
  congr 1
  symm
  have hle : ⌊u+1⌋₊ ≤ n+1 :=
    Nat.floor_le_of_le (by simpa using add_le_add_left hun (1:ℝ))
  apply sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ hle)))
  intro p hp hq
  have prime := (mem_filter.mp hp).2
  have h : u+1 < p := by
    apply (Nat.floor_lt (by linarith : 0 ≤ u+1)).mp
    by_contra! h
    exact hq (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),prime⟩)
  apply max_eq_right
  rw [Nat.cast_sub prime.one_le, Nat.cast_one]
  linarith only [h]

theorem kernel_at {s a y g : ℝ} (hs : 0 < s) (ha : 0 < a) (hy : 0 < y)
    (hg : 0 < g) (ps : Finset ℕ) :
    s/a/(s*s) * (∑ p ∈ ps, max (g - y⁻¹/(s/a) * ↑(p-1 : ℕ)) 0) =
      y * (g^2/a^2 * mass ps (y*(s/a)*g)) := by
  have ht := mul_pos hy (div_pos hs ha)
  have h : ∑ p ∈ ps, max (y*(s/a)*g - (↑(p-1 : ℕ):ℝ)) 0 =
      y*(s/a) * (∑ p ∈ ps, max (g - y⁻¹/(s/a) * ↑(p-1 : ℕ)) 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero,mul_sub]
    have he : y * (s / a) * (y⁻¹ / (s / a) * ↑(p - 1 : ℕ)) = (↑(p - 1 : ℕ):ℝ) := by
      field_simp
    rw [he]
  rw [mass,h]
  field_simp

theorem kernel_sum {s a y : ℝ} (hs : 0 < s) (ha : 0 < a) (hy : 0 < y)
    (ps : Finset ℕ) (m : ℕ) {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) :
    normalized (s*s) (s/a) (bank ps m g) y⁻¹ =
      y * ∑ j ∈ range m, (g j)^2/a^2 * mass ps (y*(s/a)*g j) := by
  rw [normalized,bank,sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl (fun j _ => kernel_at hs ha hy (hg j) ps)


theorem kernel_prime {s a y : ℝ} (hs : 0 < s) (ha : 0 < a) (hy : 0 < y)
    (n : ℕ) {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (hg' : ∀ j, g j ≤ 1)
    (hsz : y*(s/a) ≤ n) :
    normalized (s*s) (s/a) (bank ((range (n+1+1)).filter Nat.Prime) (n+1) g) y⁻¹ =
      y * ∑ j ∈ range (n+1), (g j)^2/a^2 * PrimeKernel.P (y*(s/a)*g j) := by
  rw [kernel_sum hs ha hy _ _ hg]
  congr 1
  apply sum_congr rfl
  intro j _
  have h := mul_pos hy (div_pos hs ha)
  rw [mass_eq_P (mul_pos h (hg j)) ((mul_le_of_le_one_right h.le (hg' j)).trans hsz)]

theorem P_bounds {u : ℝ} (hu : 0 < u) :
    0 ≤ PrimeKernel.P u ∧ PrimeKernel.P u ≤ 1 :=
  mass_bounds (ps:=(range (⌊u+1⌋₊+1)).filter Nat.Prime)
    (fun _ hp => (mem_filter.mp hp).2.two_le) hu

#print axioms kernel_prime
end E1189.Dual

