import ArithmeticFormula

/-! # A single generating integer for the least possible height
Select k-subsets only once. In base B the digit at place U−v counts the
accepted sets with maximum v. The top occupied place gives the minimum. -/
namespace E1189.ArithmeticIE
open Finset Narrow
set_option maxHeartbeats 1800000
variable {k U : ℕ} {T : Finset (Finset ℕ)}

def radix (U : ℕ) := 2^(candidates U).card + 1

def code (U : ℕ) (T : Finset (Finset ℕ)) : ℕ :=
  ∑ A ∈ T, (radix U)^(U - A.sup id)

theorem code_bounds (hk : 5 ≤ k) (up : leastModulus k ≤ U)
    (mem : ∀ A, A ∈ T ↔ Irred A ∧ A.card = k ∧ A.sup id ≤ U) :
    (radix U)^(U-leastModulus k) ≤ code U T ∧
    code U T < (radix U)^(U-leastModulus k+1) := by
  have h := exact_minimum k hk
  have sub : T ⊆ (candidates U).powerset := by
    intro A hA
    obtain ⟨irr,_,ub⟩ := (mem A).mp hA
    rw [mem_powerset,candidates_eq]
    exact (pool_spec irr).mpr ub
  have fewer : T.card < radix U := by
    have := card_le_card sub
    rw [card_powerset] at this
    unfold radix
    omega
  have pos : 0 < radix U := Nat.succ_pos _
  refine ⟨?_,?_⟩
  · obtain ⟨S,hs,c,e⟩ := h.1
    have m := (mem S).mpr ⟨hs,c,e.trans_le up⟩
    have val := single_le_sum (f:=fun A : Finset ℕ => (radix U)^(U-A.sup id))
      (fun _ _ => Nat.zero_le _) m
    simpa only [e,code] using val
  · have bound := sum_le_card_nsmul T (fun A => (radix U)^(U-A.sup id))
        ((radix U)^(U-leastModulus k)) (by
          intro A hA
          obtain ⟨irr,c,_⟩ := (mem A).mp hA
          have lo := h.2 ⟨A,irr,c,rfl⟩
          exact Nat.pow_le_pow_right pos (Nat.sub_le_sub_left lo U))
    rw [smul_eq_mul] at bound
    rw [pow_succ']
    exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right fewer (Nat.pow_pos pos))

theorem decode (hk : 5 ≤ k) (up : leastModulus k ≤ U)
    (mem : ∀ A, A ∈ T ↔ Irred A ∧ A.card = k ∧ A.sup id ≤ U) :
    U - Nat.log (radix U) (code U T) = leastModulus k := by
  have b := code_bounds hk up mem
  rw [Nat.log_eq_of_pow_le_of_lt_pow b.1 b.2]
  omega

#print axioms decode
end E1189.ArithmeticIE
