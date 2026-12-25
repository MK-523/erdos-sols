import WideScore
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}


theorem budget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (test : Fin 17 → Prop) [DecidablePred test] :
    (∑ r ∈ indices with test (groupIx r), points r) * u^1200 ≤
      2000000000 * ∑ p : Big u with test (side p), cap u p.val := by
  let f := fun p : ℕ => if test (groupIx (Nat.log u (p-1))) then cap u p else 0
  have bij : (∑ p : Big u with test (side p), cap u p.val) = ∑ p ∈ pool u, f p := by
    rw [sum_filter,sum_subtype (pool u) (p:=fun p => p ∈ pool u) (fun p => Iff.rfl)]
    rfl
  rw [bij]
  let A := indices.filter fun r => test (groupIx r)
  have sub : A.biUnion (band u) ⊆ pool u := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
    exact contains h (mem_filter.mp hr).1 hp
  have dis : (A : Set ℕ).PairwiseDisjoint (band u) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro p pa pb
    exact ne ((level pa).symm.trans (level pb))
  apply le_trans _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (f:=f) sub))
  rw [sum_biUnion dis,sum_mul,mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨mr,t⟩ := mem_filter.mp hr
  apply (band_budget h hs su mr).trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro p hp
  unfold f
  rw [level hp,if_pos t]

theorem twice_cross (d : Data (Fin 17) (Big u) Unit) :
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

theorem cross_budget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (d : Data (Fin 17) (Big u) Unit) (sg : d.group = side)
    (eq : ∀ p, d.R p = cap u p.val) :
    u^2400 ≤ 55*d.crossCount := by
  have all : 396912560 * u^1200 ≤ 2000000000 * ∑ p, d.R p := by
    simpa [eq,total_score] using budget h hs su (fun _ => True)
  have ext (p : Big u) : 368000000 * u^1200 ≤
      2000000000 * ∑ q with d.group q ≠ d.group p, d.R q := by
    simp_rw [sg,eq]
    exact (Nat.mul_le_mul_right _ (outside_score (side p))).trans
      (budget h hs su (fun i => i ≠ side p))
  have sumBound : (∑ p, d.R p) * (368000000 * u^1200) ≤
      2000000000 * (2 * d.crossCount) := by
    rw [← twice_cross,sum_mul,mul_sum]
    apply sum_le_sum
    intro p _
    rw [Nat.mul_left_comm 2000000000]
    exact Nat.mul_le_mul_left _ (ext p)
  have full : (396912560 * u^1200)*(368000000 * u^1200) ≤
      2000000000 * (2000000000 * (2 * d.crossCount)) := (Nat.mul_le_mul_right (368000000 * u^1200) all).trans
    (by rw [Nat.mul_assoc 2000000000 (∑ p, d.R p)]; exact Nat.mul_le_mul_left _ sumBound)
  rw [Nat.mul_mul_mul_comm, ← pow_add] at full
  change 396912560 * 368000000 * u^2400 ≤ _ at full
  omega

#print axioms cross_budget
end E1189.Wide
