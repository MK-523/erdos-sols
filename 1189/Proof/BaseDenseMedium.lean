import SharpTailUnion
namespace E1189.SharpTail
open Finset

structure Medium (b d c K t x : ℕ) where
  ι : Type
  I : Finset ι
  G : ι → Finset ℕ
  group : ℕ → ι
  U : ι → ℕ
  count : I.card ≤ 4*K*(Nat.log 2 (b^c)+1)
  exact_band : I.biUnion G = band (b^d) (b^c)
  dis : Set.PairwiseDisjoint (↑I : Set ι) G
  inhabited : ∀ i ∈ I, (G i).Nonempty
  member : ∀ p ∈ band (b^d) (b^c), group p ∈ I ∧ p ∈ G (group p)
  fits : ∀ i ∈ I, ∀ p ∈ G i, p ≤ U i ∧ K * U i ≤ (K+1) * p
  top : ∀ i ∈ I, U i ≤ b^c
  price : ∀ i ∈ I, K * (G i).card ≤ U i
  loss : t * (collisions x I G).card ≤ x
end E1189.SharpTail
