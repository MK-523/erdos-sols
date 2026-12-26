import Dilates
import QDyadic

/-! An explicit upper density estimate for integers with no odd divisor
in a fixed range. Only finite sets and integer arithmetic are used. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3400000
variable {A : Finset ℕ} {N B H K R : ℕ}

theorem odd_sieve (bp : 0 < B) (even : 2 ∣ B)
    (smooth : ∀ d, 0 < d → d < H → d ∣ B) (large : B*2^R+1 ≤ K)
    (np : 0 < N) (common : ∀ d, 0 < d → d ≤ K → d ∣ N)
    (sub : ∀ x ∈ A, x < N) (esc : ∀ x ∈ A, Escapes H K x) :
    R*A.card ≤ 2*B*N := by
  let F := fun t => dilateSet A N (B*t+1)
  have size (t : ℕ) (ht : t < 2^R) : B*t+1 ≤ K :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left B ht.le) 1).trans large
  have good (t : ℕ) (ht : t < 2^R) (x : ℕ) (hx : x ∈ A) :
      Nat.gcd (B*t+1) x = 1 := escape_gcd smooth even t (size t ht) (esc x hx)
  have dis : (range (2^R) : Set ℕ).PairwiseDisjoint F := by
    intro t ht u hu ne
    have lt := mem_range.mp ht
    have lu := mem_range.mp hu
    apply disjoint_left.mpr
    intro z hz hu'
    have a := dilate_divisor (q:=B*u+1) (common _ (Nat.succ_pos _) (size t lt)) (good t lt) hz hu'
    have b := dilate_divisor (q:=B*t+1) (common _ (Nat.succ_pos _) (size u lu)) (good u lu) hu' hz
    exact ne (Nat.eq_of_mul_eq_mul_left bp (Nat.succ.inj (Nat.dvd_antisymm a b)))
  have total : ∑ t ∈ range (2^R), (F t).card ≤ N := by
    rw [← card_biUnion dis]
    suffices ((range (2^R)).biUnion F) ⊆ range N from (card_le_card this).trans (card_range _).le
    intro z hz
    obtain ⟨t,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ np)
  exact (q_dyadic (fun t => (F t).card) A.card B R bp
    (fun t _ => dilate_size np (Nat.succ_pos (B*t)) sub)).trans (Nat.mul_le_mul_left _ total)

#print axioms odd_sieve
end Credit357

namespace Credit357
set_option maxHeartbeats 2900000

theorem q_force {C H G n T t : ℕ} (hp : 0 < H) (large : H ≤ n)
    (level : 8*(C^2*(t+1)) < H) (mass : n ≤ 2*C*G) (cap : G ≤ n)
    (cs : G^2 ≤ (n/H+1)*(G+T)) : t*n < T := by
  have np := hp.trans_le large
  have q : H*(n/H+1) ≤ 2*n := by
    rw [Nat.mul_succ]
    have := Nat.mul_div_le n H
    omega
  by_contra! low
  have limit : G+T ≤ (t+1)*n := by rw [Nat.succ_mul]; omega
  have final : H*(n*n) ≤ 8*(C^2*(t+1))*(n*n) := by
    calc
      _ ≤ H*((2*C*G)*(2*C*G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul mass mass)
      _ = (2*C)*(2*C)*(H*G^2) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (2*C)*(2*C)*(H*((n/H+1)*(G+T))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cs)
      _ = (2*C)*(2*C)*(H*(n/H+1)*(G+T)) := by rw [Nat.mul_assoc H]
      _ ≤ (2*C)*(2*C)*(2*n*((t+1)*n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul q limit)
      _ = _ := by rw [Nat.pow_two,show 8=2*2*2 by decide]; ac_rfl
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right final (Nat.mul_pos np np)) level

#print axioms q_force
end Credit357
