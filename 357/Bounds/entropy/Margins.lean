import Lean.Elab.Tactic.Omega
namespace Margins357
/-- One crowded gap, retaining the first internal spacing deficit
and paying for the others by the extra nominal spacing. -/
theorem crowded {m Λ T F G d D : Nat} (crowd : 2 ≤ m)
    (width : 6 + 12*(m-1) + 2*T ≤ 15 + Λ + F + G + d + D)
    (other : D ≤ 8*(m-2)) (covered : F ≤ 2*T) :
    3*(m-1) ≤ Λ + G + d := by omega

/-- Matching edges can meet a run of four positions at most twice. -/
theorem overlap {v i j k : Nat}
    (first : i < v) (last : v ≤ i+4)
    (next : i+2 ≤ j) (again : j+2 ≤ k) :
    ¬ (k < v ∧ v ≤ k+4) := by omega

/-- The terminal inequality in units of four, with an explicit error. -/
theorem substitute {L M n m A B X Y e : Nat}
    (ratio : 4*M = 5*L)
    (left : 3*n+A = L+2*X)
    (right : 3*m+B = M+2*Y)
    (packing : 3*m ≤ 3*n + 6*A + B + 6*Y + e) :
    L ≤ 4*(5*A + 2*B + 2*X + 4*Y + e) := by omega

#print axioms crowded
#print axioms overlap
#print axioms substitute
end Margins357

namespace Margins357

/-- Four possible internal first edges preceding a singleton. Its own
center may start a crowded gap and the center four earlier may end one. -/
theorem classify {a b c d f l : Nat}
    (ab : a+b ≤ 1) (bc : b+c ≤ 1) (cd : c+d ≤ 1)
    (df : d+f ≤ 1) (la : l+a ≤ 1) :
    2*(a+b+c+d)+f+l ≤ 5 ∧
    (4 < 2*(a+b+c+d)+f+l →
      (a = 1 ∧ c = 1 ∧ f = 1 ∧ b+d+l = 0) ∨
      (l = 1 ∧ b = 1 ∧ d = 1 ∧ a+c+f = 0)) := by omega

theorem shortage {q x r : Nat} (small : q ≤ 2) (flags : 2*q ≤ x)
    (credit : 3+r = x) (deficit : r < q) :
    (q = 1 ∧ x = 3 ∧ r = 0) ∨ (q = 2 ∧ x = 4 ∧ r = 1) := by omega

theorem bridge_one {v s e f g h : Nat} (limited : v ≤ 1)
    (space : 10 ≤ s+2*v) (account : e+f+g+h = s)
    (flags : e+f+v ≤ 6) (short : g = 0) : 3 ≤ h := by omega

theorem bridge_two {s e f g h : Nat}
    (space : 8 ≤ s) (account : e+f+g+h = s)
    (flags : e+f ≤ 6) (short : g ≤ 1) : 1 ≤ h := by omega

theorem refined {L M n m A B X Y e : Nat}
    (ratio : 4*M = 5*L)
    (left : 3*n+A = L+2*X)
    (right : 3*m+B = M+2*Y)
    (packing : 3*m ≤ 3*n + 6*A + B + 4*Y + e) :
    L ≤ 4*(5*A + 2*B + 2*X + 2*Y + e) := by omega

#print axioms classify
#print axioms shortage
#print axioms bridge_one
#print axioms bridge_two
#print axioms refined
end Margins357
