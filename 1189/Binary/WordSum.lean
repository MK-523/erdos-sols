import Moments1189

/-!
Binary subset addresses pack the individual signed counts into one sum.
The elementary symmetric coefficient selects the number of moduli.
-/
namespace E1189.Binary
open Finset
noncomputable section

def address (S : Finset ℕ) : ℕ := ∑ d ∈ S, 2^d

private theorem address_range_lt (m : ℕ) : address (range m) < 2^m := by
  unfold address
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem address_compare {S T : Finset ℕ} {m : ℕ}
    (hm : m ∈ S \ T) (hb : ∀ y ∈ T \ S, y ≤ m) : address T < address S := by
  have sub : T \ S ⊆ range m := by
    intro y hy
    refine mem_range.mpr (lt_of_le_of_ne (hb y hy) ?_)
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_sdiff.mp hm).1
  have small : address (T \ S) < address (S \ T) := calc
    address (T \ S) ≤ address (range m) := sum_le_sum_of_subset sub
    _ < 2^m := address_range_lt m
    _ ≤ address (S \ T) := single_le_sum (f := fun d => 2^d) (fun _ _ => Nat.zero_le _) hm
  unfold address at *
  rw [← sum_inter_add_sum_sdiff T S, ← sum_inter_add_sum_sdiff S T, inter_comm T S]
  exact Nat.add_lt_add_left small _

theorem address_injective : Function.Injective address := by
  intro S T he
  by_contra hn
  have h : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_cases hst : S ⊆ T
    · exact (sdiff_nonempty.mpr (fun hts => hn (Subset.antisymm hst hts))).mono
        subset_union_right
    · exact (sdiff_nonempty.mpr hst).mono subset_union_left
  rcases mem_union.mp (max'_mem _ h) with hm | hm
  · exact (address_compare hm (fun y hy => le_max' _ y (mem_union_right _ hy))).ne he.symm
  · exact (address_compare hm (fun y hy => le_max' _ y (mem_union_left _ hy))).ne he

def packed (V : Finset ℕ) (k m s : ℕ) : ℚ :=
  ∑ T ∈ (range (2^k)).powerset, (-1:ℚ)^T.card *
    Moments.elem V (fun d => (((2^(2*m))^(2^d) : ℕ):ℚ) *
      ((d:ℚ) + s - Moments.holes T d)) k

theorem packed_eq (V : Finset ℕ) (k m s : ℕ) :
    packed V k m s = ∑ S ∈ V.powersetCard k,
      (((2^(2*m))^(address S) : ℕ):ℚ) * Moments.z S (range (2^k)) s := by
  unfold packed Moments.z
  simp only [Moments.elem_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib, ← Nat.cast_prod, prod_pow_eq_pow_sum, address, mul_left_comm]

#print axioms address_injective
#print axioms packed_eq
end
end E1189.Binary
