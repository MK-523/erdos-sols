import QDensity
import QSymmetry

/-! Fixed-radius local symmetry can hold at scattered indices.
No compatibility between the different neighborhoods is needed. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {S : ℕ → ℕ} {m n H C t K : ℕ} {I : Finset ℕ}

theorem centered_many (g : Increasing S m n) (ht : 2 ≤ H) (level : 8*(C^2*(t+1)) < H)
    (size : radiusBound C H ≤ K) (big : Nat.factorial K ≤ n)
    (hn : H ≤ n) (density : n ≤ C*I.card)
    (room : ∀ i ∈ I, K ≤ i ∧ i+K < m)
    (sym : ∀ i ∈ I, ∀ b ≤ K, termAt S (i-b)+termAt S (i+b) = 2*termAt S i) :
    t*n < (collisions S m).card := by
  let A := I.image (termAt S)
  have im (i : ℕ) (hi : i ∈ I) : i < m := by have := room i hi; omega
  have card : A.card = I.card := by
    unfold A
    apply card_image_of_injOn
    intro i hi j hj eq
    have h := im i hi
    have k := im j hj
    unfold termAt at eq
    rcases lt_trichotomy i j with a|a|a
    · have := g.inc i j a k
      omega
    · exact a
    · have := g.inc j i a h
      omega
  have sub : ∀ x ∈ A, 0 < x ∧ x ≤ n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := g.cap i (im i hi)
    have := g.pos i (im i hi)
    unfold termAt
    omega
  refine many_means ht level size big hn sub (by rwa [card]) ?_
  intro x hx d _ dk odd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,up⟩ := room i hi
  have e : d = 2*(d/2)+1 := by omega
  refine ⟨i-d/2, i+d/2+1, by omega, by omega, by omega, ?_⟩
  have h := symmetric_sum g (i:=i) (k:=d/2) (by omega) (by omega)
    (fun b hb => sym i hi b (by omega))
  rwa [← e] at h

theorem centered_half (g : Increasing S m n)
    (size : radiusBound C (16*C^2+2) ≤ K) (big : Nat.factorial K ≤ n)
    (hn : 16*C^2+2 ≤ n) (density : n ≤ C*I.card)
    (room : ∀ i ∈ I, K ≤ i ∧ i+K < m)
    (sym : ∀ i ∈ I, ∀ b ≤ K, termAt S (i-b)+termAt S (i+b) = 2*termAt S i) :
    m+1 < 2*(collisions S m).card := by
  have many := centered_many (t:=1) (C:=C) (H:=16*C^2+2) g (by omega)
    (by rw [Nat.mul_comm (C^2)]; omega) size big hn density room sym
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have := termLower g (i:=m-1) (by omega)
    have := g.cap (m-1) (by omega)
    omega
  omega

#print axioms centered_many
#print axioms centered_half
end Credit357
