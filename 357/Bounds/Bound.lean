import Prices
open Finset Count357
namespace Joint357
variable {n k : ℕ} {S : ℕ → ℤ}

/-- External finite-scan input. W0 and W1 include their own assigned
middle vacancies. R counts the remaining middle vacancies. -/
def Scan (n k : ℕ) (S : ℕ → ℤ) : Prop :=
  11*(9*n/5-3*n/2) ≤ 15*(∑ x ∈ upper n, first n k S x)+1324 ∧
  11*(9*n/5-27*n/16) ≤ 15*(∑ x ∈ upper n, lateF n k S x)+1324 ∧
  ∃ W0 W1 R : ℕ,
    W0+W1+6*R ≤ (∑ x ∈ upper n, rear n k S x) ∧
    65*(243*n/128-9*n/5) ≤ 100*W0+8390 ∧
    57*(2*n-243*n/128) ≤ 100*W1+9518 ∧
    26*n ≤ 400*(4*(holes n k S).card + 6*R + 31)

lemma frontBound {n f b : ℕ} (f0 : 11*(9*n/5-3*n/2) ≤ 15*f+1324)
    (b0 : 11*(9*n/5-27*n/16) ≤ 15*b+1324) :
    11*n ≤ 50*f+4450 ∧ 33*n ≤ 400*b+35600 := by omega

lemma rearBound {n a b : ℕ} (a0 : 65*(243*n/128-9*n/5) ≤ 100*a+8390)
    (b0 : 57*(2*n-243*n/128) ≤ 100*b+9518) :
    39*n ≤ 320*(a+b+180) := by omega

theorem total (g : Good n k S) (h : Scan n k S) :
    1733*n ≤ 4800*((∑ x ∈ upper n, fee n k S x)+302) := by
  obtain ⟨f,b,a,c,r,u,a0,c0,e⟩ := h
  obtain ⟨fl,bl⟩ := frontBound f b
  have rr := rearBound a0 c0
  have m := balance g
  omega

theorem bound (g : Good n k S) (h : Scan n k S) :
    (57600*k - (27067*n+57600*28))^2 ≤ 57600^2 * (2*n) := by
  have t := total g h
  have b := capacity g
  have a : 57600*k - (27067*n+57600*28) ≤ 57600*(early n k S).card := by omega
  apply (Nat.pow_le_pow_left a 2).trans
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (earlyBound g)

#print axioms total
#print axioms bound
end Joint357
