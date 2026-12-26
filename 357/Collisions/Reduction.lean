import Greedy
import SparseTest

/-! Unconditional equivalences for the ordered collision question.
The lower bounds being compared are goals, not hypotheses of the equivalences. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000

theorem deflation : Deflation := by
  intro S m n g hn b hb
  obtain ⟨R,h,_,_,_,count⟩ := thinning g hn hb
  exact ⟨R,h,count⟩

theorem half_super : HalfTarget ↔ SuperTarget := half_iff_super deflation
theorem half_sparse_test : HalfTarget ↔ SparseTarget := half_iff_sparse deflation

/-- The usual sublinearity statement in reciprocal integer form. -/
def OneTarget : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ,
    ∀ {S : ℕ → ℕ} {m n : ℕ}, N ≤ n → n ≤ d*m → Increasing S m n →
      0 < (collisions S m).card

def LocalTarget : Prop :=
  ∀ b d : ℕ, 0 < d → ∃ N : ℕ,
    ∀ {S : ℕ → ℕ} {m n : ℕ}, N ≤ n → n ≤ d*m → Increasing S m n →
      ∃ k < m, b < (fresh S k).card

theorem one_local : OneTarget ↔ LocalTarget := by
  constructor
  · intro h b d hd
    obtain ⟨N,t⟩ := h (3*(b+1)*d) (Nat.mul_pos (by omega) hd)
    refine ⟨N+1,?_⟩
    intro S m n hn den g
    by_contra! small
    obtain ⟨R,r,zero⟩ := clean_of_local_bound g (by omega) (Nat.succ_pos b)
      (fun k hk => Nat.lt_succ_of_le (small k hk))
    have big : N ≤ 3*(b+1)*n := by
      have := Nat.mul_le_mul_right n (show 1 ≤ 3*(b+1) by omega)
      omega
    have cap := Nat.mul_le_mul_left (3*(b+1)) den
    rw [← Nat.mul_assoc] at cap
    have := t big cap r
    omega
  · intro h d hd
    obtain ⟨N,t⟩ := h 0 d hd
    refine ⟨N,?_⟩
    intro S m n hn den g
    obtain ⟨k,hk,hit⟩ := t hn den g
    obtain ⟨⟨i,j,p,l⟩,mem⟩ := card_pos.mp hit
    obtain ⟨ij,pl,jl,el,eq⟩ := mem_fresh.mp mem
    have yes : (i,j,p,l) ∈ pairs S m := mem_pairs.mpr ⟨ij,pl,jl,by omega,eq⟩
    rw [count_eq g,ordered]
    have := card_pos.mpr (show (pairs S m).Nonempty from ⟨_,yes⟩)
    omega

theorem half_one (h : HalfTarget) : OneTarget := by
  intro d hd
  obtain ⟨N,t⟩ := h d hd
  refine ⟨N,?_⟩
  intro S m n hn den g
  have := t hn den g
  omega

#print axioms deflation
#print axioms half_super
#print axioms half_sparse_test
#print axioms one_local
#print axioms half_one
end Credit357
