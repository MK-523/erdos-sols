import Lean.Elab.Tactic.Omega
namespace Triad357.Speed
variable {P F B W H R n k u lo hi : Nat}

/-- Prefixes produce a global bound in the same integer units. -/
theorem chain (A : Nat → Nat) (lo hi rate slack : Nat) (ord : lo ≤ hi)
    (test : ∀ s, lo ≤ s → s < hi →
      (∃ j, 1 ≤ j ∧ s+j ≤ hi ∧ A s + rate*j ≤ A (s+j)) ∨
      A s + rate*hi ≤ A hi + rate*s + slack) :
    A lo + rate*hi ≤ A hi + rate*lo + slack := by
  suffices aux : ∀ d s, hi-s = d → lo ≤ s → s ≤ hi →
      A s + rate*hi ≤ A hi + rate*s + slack from aux _ lo rfl (Nat.le_refl _) ord
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s eq hs low
    by_cases atEnd : s = hi
    · subst s; omega
    rcases test s hs (by omega) with ⟨j,pos,last,pay⟩|endgame
    · have more := ih (d-j) (by omega) (s+j) (by omega) (by omega) last
      rw [Nat.mul_add] at more
      omega
    · exact endgame

/-- Every increment C(s+j)-C(s) is even. A strict win by time 90
yields a factor of 90/89. -/
theorem strict (C : Nat → Nat)
    (left : lo = n/2+1) (right : hi = max lo (9*n/16))
    (cap : C hi ≤ C lo+2*H+3*R)
    (test : ∀ s, lo ≤ s → s < hi →
      (∃ j, 1 ≤ j ∧ j ≤ 90 ∧ s+j ≤ hi ∧ 2*C s+j < 2*C (s+j)) ∨
      (hi < s+90 ∧ 2*C s+hi ≤ 2*C hi+s+25)) :
    90*n ≤ 16*89*(4*H+6*R+29) := by
  have h := chain (fun i => 178*C i) lo hi 90 (89*26) (by omega) (by
    intro s a b
    rcases test s a b with ⟨j,hj,up,last,c⟩|e
    · exact Or.inl ⟨j,hj,last,by omega⟩
    · right; omega)
  omega

theorem strict_price
    (fund : 12*k + P ≤ 6*n + 12*u + 72)
    (total : P = F + W + 6*R)
    (slow : 33*n ≤ 400*B + 35600)
    (fast : 11*n ≤ 100*W + 6600)
    (full : 11*n ≤ 50*F + 4450)
    (a : 12*H+B ≤ F+6)
    (vac : 90*n ≤ 16*89*(4*H+6*R+29)) :
    1281600*k ≤ 603701*n + 1281600*u + 27554400 := by omega

#print axioms chain
#print axioms strict
#print axioms strict_price

/-- Each 120-position test uses 26 points per scanned integer and
charges 100 per hole and 150 per free vacancy. -/
theorem bonus (C : Nat → Nat)
    (left : lo = n/2+1) (right : hi = max lo (9*n/16))
    (cap : C hi ≤ C lo+4*H+6*R)
    (test : ∀ s, lo ≤ s → s < hi →
      (∃ j, 1 ≤ j ∧ s+j ≤ hi ∧ 25*C s+26*j ≤ 25*C (s+j)) ∨
      25*C s+26*hi ≤ 25*C hi+26*s+700) :
    26*n ≤ 16*25*(4*H+6*R+31) := by
  have := chain (fun i => 25*C i) lo hi 26 700 (by omega) test
  omega

theorem bonus_price {Z : Nat}
    (total : P = F + W + 6*R)
    (slow : 33*n ≤ 400*B + 35600)
    (fast : 11*n ≤ 100*W + 6600)
    (full : 11*n ≤ 50*F + 4450)
    (a : 12*H+B+6*Z ≤ F+6)
    (vac : 26*n ≤ 16*25*(4*H+6*R+31)) :
    419*n + 2400*Z ≤ 1200*(P+188) := by omega

theorem bonus_final
    (fund : 12*k + P ≤ 6*n + 12*u + 72)
    (price : 419*n ≤ 1200*(P+188)) :
    14400*k ≤ 6781*n + 14400*u + 312000 := by omega

#print axioms bonus
#print axioms bonus_price
#print axioms bonus_final
end Triad357.Speed

