import DesignExamples

namespace E552.Design
open E552.Defect E552.PosSpec

/-- The constant 1 in the c² scale is an absolute ceiling even for one
row of off-diagonal intersections, for our prescribed row size. -/
theorem ceiling {k c b : Nat} (large : 2 ≤ k) :
    let r := rowsize k c b
    r*(r-1) ≤ (k^2-1)*c^2 := by
  intro r
  have row : r ≤ (k-1)*c := by
    unfold r rowsize
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have sq : (k-1)*(k-1) ≤ k^2-1 := by
    have u := Nat.mul_le_mul_right k (show k-1+1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at u
    have := Nat.mul_le_mul_left (k-1) (show k-1 ≤ k by omega)
    rw [Nat.pow_two]
    omega
  have rt := Nat.mul_le_mul row (Nat.le_trans (Nat.sub_le r 1) row)
  rw [Nat.mul_mul_mul_comm (k-1) c (k-1) c,← Nat.pow_two c] at rt
  exact Nat.le_trans rt (Nat.mul_le_mul_right _ sq)

/-- At each x, the least intersection lies in a sharp interval.
The witness relation T simultaneously attains the uniform lower bound. -/
theorem row_optimal {k c b m : Nat} (h : Host k c m b) :
    ∃ H T : Rows, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
      (∀ x, x<k^2 → (H x).length=k-c) ∧
      (∀ x, x<k^2 → (T x).Nodup ∧ T x ⊆ D (k^2) H x ∧ (T x).length=rowsize k c b) ∧
      (∀ z, z<k^2 → ((V (k^2)).filter fun y => decide (z ∈ T y)).length=rowsize k c b) ∧
      ∀ x, x<k^2 →
      (∀ y, y<k^2 → x≠y → m*c^2 ≤ (m+1)*hits T (T x) y) ∧
      ∃ y, y<k^2 ∧ x≠y ∧ hits T (T x) y ≤ c^2 := by
  obtain ⟨H,s,u,reg,large,_,_,_,_,T,ro,co,lo,_,_,_,avg⟩ := h
  have kl : 2 ≤ k := by omega
  have kk := Nat.pow_le_pow_left kl 2
  refine ⟨H,T,s,u,reg,ro,co,fun x hx => ⟨lo x hx,?_⟩⟩
  apply Classical.byContradiction
  intro no
  have sub : [x] ⊆ V (k^2) := by simp [V,hx]
  have add : S (V (k^2)) (fun _ => c^2+1) ≤
      S (V (k^2)) (fun y => (if x=y then 0 else hits T (T x) y) +
        (if y ∈ [x] then c^2+1 else 0)) := by
    refine S_le fun y hy => ?_
    by_cases xy : x=y
    · subst y; simp
    · have hh : c^2 < hits T (T x) y := Nat.lt_of_not_ge fun e =>
        no ⟨y,List.mem_range.mp hy,xy,e⟩
      rw [if_neg xy]; omega
  rw [S_const,List.length_range,S_add,avg x hx,← S_sub (by simp) List.nodup_range sub
    (fun _ => c^2+1),S_const,List.length_singleton,Nat.one_mul,Nat.mul_add,
    Nat.mul_one] at add
  have bound := ceiling (b:=b) (c:=c) kl
  dsimp only at bound
  rw [Nat.sub_mul,Nat.one_mul] at bound
  have le := Nat.mul_le_mul_right (c^2) (show 1 ≤ k^2 by omega)
  rw [Nat.one_mul] at le
  omega

#print axioms row_optimal
end E552.Design

