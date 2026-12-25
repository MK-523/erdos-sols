import TenBudgetSums
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u s : ℕ}
theorem twiceCross (d : System u) :
    (∑ p, d.R p * ∑ q with d.group q ≠ d.group p, d.R q) = 2*d.crossCount := by
  let F := fun p q => if p < q ∧ d.group p ≠ d.group q then d.R p*d.R q else 0
  have eq : d.crossCount = ∑ p, ∑ q, F p q := by
    let b : Big u × Big u → Prop := fun z => z.1 < z.2 ∧ d.group z.1 ≠ d.group z.2
    let fin : Fintype (Subtype b) := (inferInstance : Fintype d.Pair)
    let T := univ.filter b
    have au := sum_subtype T (p:=b) (F:=fin) (by simp [T]) (fun z => d.R z.1 * d.R z.2)
    unfold T at au
    rw [sum_filter,Fintype.sum_prod_type] at au
    exact au.symm
  rw [two_mul,eq]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rcases lt_trichotomy p q with a|a|a
  · simp [F,a,not_lt.mpr a.le,ne_comm (a:=d.group p)]
  · subst q
    simp [F]
  · simp [F,a,not_lt.mpr a.le,Nat.mul_comm (d.R p)]


theorem crossBound (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (d : System u) (group : d.group = side) (R : ∀ p, d.R p = topR p) :
    15996 * u^2400 ≤ 1000000 * d.crossCount := by
  have all : 186 * u^1200 ≤ 1000 * ∑ p, d.R p := by
    simp_rw [R]
    exact totalR h hs su
  have ext (p : Big u) : 172 * u^1200 ≤
      1000 * ∑ q with d.group q ≠ d.group p, d.R q := by
    simp_rw [group,R]
    exact outsideR h hs su (side p)
  have sumBound : (∑ p, d.R p) * (172 * u^1200) ≤
      1000 * (2 * d.crossCount) := by
    rw [← twiceCross,sum_mul,mul_sum]
    apply sum_le_sum
    intro p _
    rw [Nat.mul_left_comm 1000]
    exact Nat.mul_le_mul_left _ (ext p)
  have full : (186 * u^1200)*(172 * u^1200) ≤
      1000 * (1000 * (2 * d.crossCount)) := (Nat.mul_le_mul_right (172 * u^1200) all).trans
    (by rw [Nat.mul_assoc 1000 (∑ p, d.R p)]; exact Nat.mul_le_mul_left _ sumBound)
  rw [Nat.mul_mul_mul_comm, ← pow_add] at full
  change 186 * 172 * u^2400 ≤ _ at full
  omega

theorem mixedProduct (d : System u) (t : ∀ p b, d.t p b = topT p b)
    (r : ∀ b, d.r b = depthQ b) :
    (∑ p, ∑ b, (d.r b - 1) * d.t p b) =
      (∑ q : Mid u, scaled u 700 q.val) *
      ∑ p : Big u with u^1002 < p.val, scaled u 1100 p.val := by
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_option,sum_mul]
  simp only [r,t,depthQ,topT,mul_zero,zero_add,Nat.add_sub_cancel_left]

theorem mixedBound (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (d : System u) (t : ∀ p b, d.t p b = topT p b) (r : ∀ b, d.r b = depthQ b) :
    9856 * u^2400 ≤ 1000000 * ∑ p, ∑ b, (d.r b - 1) * d.t p b := by
  rw [mixedProduct d t r]
  have m := Nat.mul_le_mul (totalQ h hs su) (totalT h hs su)
  rw [Nat.mul_mul_mul_comm, ← pow_add, Nat.mul_mul_mul_comm 1000] at m
  exact m

theorem capacity (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (d : Data (Fin 17) (Big u) (Q u)) (group : d.group = side)
    (R : ∀ p, d.R p = topR p) (t : ∀ p b, d.t p b = topT p b)
    (r : ∀ b, d.r b = depthQ b) : u^2400 ≤ 39*d.count := by
  have c := crossBound h hs su d group R
  have m := mixedBound h hs su d t r
  unfold Construct.Data.count
  omega

#print axioms capacity
end E1189.Ten
