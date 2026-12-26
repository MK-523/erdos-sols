import RegBase

namespace E552.Reg

/-- The sharper growth bound permits T = 8C+1.
    The linear term also supplies the degree comparison at C = 1. -/
def strong_threshold (C : Nat) : Nat := max (101*C) ((8*C+1)*(10*C+1))

theorem strong_estimates {k d C : Nat} (hc : 0 < C) (hd : k ≤ d+C)
    (large : strong_threshold C < k) :
    ∃ q T : Nat, 0 < k ∧ 0 < T ∧ 100*k ≤ 101*d ∧ k ≤ 6*q ∧
      (2*q+2)+(q+(2*q+2)) ≤ d ∧ T*(2*C+T) < k ∧
      ∀ a b : Nat, k^2 ≤ 8*a → a ≤ C*(b+(2*q+2))+(2*q+2) → k^2 ≤ T*b := by
  let T := 8*C+1
  let q := k/6+1
  unfold strong_threshold at large
  have big : T*(2*C+T) < k := by
    rw [show 2*C+T = 10*C+1 by unfold T; omega]
    exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) large
  have slack : 101*C < k := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large
  have round : k ≤ 6*q ∧ 6*q ≤ k+6 := by unfold q; omega
  refine ⟨q,T,by omega,by unfold T; omega,by omega,round.1,by omega,big,?_⟩
  intro a b lower upper
  let u := 2*q+2
  let err := 8*((C+1)*u)
  have small : T*err ≤ k^2 := by
    have half : 2*u ≤ k := by unfold u; omega
    have cap : err ≤ (2*C+T)*k := by
      have e : err = (4*(C+1))*(2*u) := by
        unfold err
        rw [← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_right_comm 4 (C+1) 2]
      rw [e]
      exact Nat.mul_le_mul (by unfold T; omega) half
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_left T cap) (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right k (Nat.le_of_lt big))
  have base : k^2 ≤ 8*C*b + err := by
    have e : a ≤ C*b + (C+1)*u := by
      unfold u
      rw [Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_add C] at upper
      omega
    have h := Nat.mul_le_mul_left 8 e
    rw [Nat.mul_add,← Nat.mul_assoc 8 C b] at h
    exact Nat.le_trans lower h
  -- The unit added to 8C absorbs the entire error term.
  have absorb : err ≤ b := by
    apply Nat.le_of_not_lt
    intro lt
    have h := Nat.mul_lt_mul_of_pos_left lt (show 0 < 8*C by omega)
    unfold T at small
    rw [Nat.add_mul,Nat.one_mul] at small
    omega
  unfold T
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms E552.Reg.strong_estimates
end E552.Reg
