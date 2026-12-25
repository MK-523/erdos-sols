import SharpSmoothProfile

/-! # Upper modulus of continuity for the square-root smooth profile -/
namespace E1189.SharpPool
open Finset
set_option maxHeartbeats 1400000
variable {x y : ℕ}

theorem profile_growth (le : y ≤ x) :
    profile x ≤ profile y + 2*(x-y) + 2*x.sqrt := by
  let A := largePrimes y
  let B := largePrimes x
  let D := A \ (A ∩ B)
  have sub : D ⊆ Ioc y.sqrt x.sqrt := by
    intro p hp
    obtain ⟨a,ne⟩ := mem_sdiff.mp hp
    obtain ⟨u,pr,gt⟩ := mem_filter.mp a
    refine mem_Ioc.mpr ⟨Nat.sqrt_lt.mpr gt, Nat.le_sqrt.mpr ?_⟩
    by_contra! lt
    apply ne
    exact mem_inter.mpr ⟨a,mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp u).trans_le (Nat.succ_le_succ le)),pr,lt⟩⟩
  have card : D.card ≤ x.sqrt-y.sqrt := by simpa using card_le_card sub
  have rs := Nat.sqrt_le_sqrt le
  have dropped : (∑ p ∈ D, y/p) ≤ (x-y) + 2*x.sqrt := by
    calc
      _ ≤ ∑ _p ∈ D, y.sqrt := by
        apply sum_le_sum
        intro p hp
        have lt := (mem_Ioc.mp (sub hp)).1
        apply Nat.le_of_lt_succ
        exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt lt)).mpr
          ((Nat.lt_succ_sqrt y).trans_le (Nat.mul_le_mul_left _ lt))
      _ = D.card * y.sqrt := by simp
      _ ≤ (x.sqrt-y.sqrt)*y.sqrt := Nat.mul_le_mul_right _ card
      _ ≤ _ := by
        rw [Nat.sub_mul]
        have aux := (Nat.mul_le_mul_left x.sqrt rs).trans (Nat.sqrt_le x)
        have bound := Nat.sqrt_le_add y
        omega
  have kept : (∑ p ∈ A ∩ B, y/p) ≤ toll x := by
    apply le_trans _ (sum_le_sum_of_subset (show A ∩ B ⊆ B from inter_subset_right))
    exact sum_le_sum fun p _ => Nat.div_le_div_right le
  have split : (∑ p ∈ D, y/p) + (∑ p ∈ A ∩ B, y/p) = toll y :=
    sum_sdiff (show A ∩ B ⊆ A from inter_subset_left)
  have hx := accounting x
  have hy := accounting y
  omega

#print axioms profile_growth
end E1189.SharpPool
