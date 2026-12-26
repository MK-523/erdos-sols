import CollisionCount

namespace Credit357
open Finset

/-- Some block of length k has arithmetic mean x. -/
def realizes (S : ℕ → ℕ) (m x k : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ m ∧ j-i = k ∧ S j-S i = k*x

private def windowCenters (S : ℕ → ℕ) (z : Pair) : ℕ × ℕ :=
  let (i,j,k,l) := z
  ((S j-S i)/(j-i), (S l-S k)/(l-k))

/-- Distinct means x,y with a common quotient x/d(x) = y/d(y) give
equal block sums using the swapped lengths d(y),d(x). The ordered
pair of means can be recovered from the two blocks. -/
theorem window_pairs {S : ℕ → ℕ} {m : ℕ} (A : Finset ℕ) (d : ℕ → ℕ)
    (positive : ∀ x ∈ A, 0 < x) (dp : ∀ x ∈ A, 0 < d x)
    (divides : ∀ x ∈ A, d x ∣ x)
    (windows : ∀ x ∈ A, ∀ y ∈ A, realizes S m x (d y)) :
    ((A ×ˢ A).filter fun z => z.1 ≠ z.2 ∧ z.1 / d z.1 = z.2 / d z.2).card ≤
      (collisions S m).card := by
  have sub : ((A ×ˢ A).filter fun z => z.1 ≠ z.2 ∧ z.1 / d z.1 = z.2 / d z.2) ⊆
      (collisions S m).image (windowCenters S) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,ne,quot⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change x ≠ y at ne
    change x / d x = y / d y at quot
    obtain ⟨i,j,ij,jm,len₁,sum₁⟩ := windows x hx y hy
    obtain ⟨k,l,kl,lm,len₂,sum₂⟩ := windows y hy x hx
    have same : S j-S i = S l-S k := by
      calc
        _ = d y * x := sum₁
        _ = d y * (x / d x * d x) := by rw [Nat.div_mul_cancel (divides x hx)]
        _ = d x * (y / d y * d y) := by rw [quot]; ac_rfl
        _ = d x * y := by rw [Nat.div_mul_cancel (divides y hy)]
        _ = _ := sum₂.symm
    have first : (S j-S i)/(j-i) = x := by
      rw [len₁,sum₁,Nat.mul_div_cancel_left _ (dp y hy)]
    have second : (S l-S k)/(l-k) = y := by
      rw [len₂,sum₂,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos
        (divides x hx) (positive x hx))]
    have distinct : (i,j) ≠ (k,l) := by
      rintro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ne (first.symm.trans second)
    refine mem_image.mpr ⟨(i,j,k,l),?_,?_⟩
    · simp only [collisions,mem_filter,mem_product,mem_range]
      exact ⟨⟨by omega,by omega,by omega,by omega⟩,ij,kl,distinct,same⟩
    · exact Prod.ext first second
  exact (card_le_card sub).trans card_image_le

#print axioms window_pairs
end Credit357
