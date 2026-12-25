import TenCore
/-! Exact band scores for the three scaled weights. -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {u s r : ℕ}

theorem score900 : (∑ r ∈ Ico 900 1193, points r) = 281694546 := by decide +kernel
theorem score1002 : (∑ r ∈ Ico 1002 1193, points r) = 174392827 := by decide +kernel
theorem score1100 : (∑ r ∈ Ico 1100 1193, points r) = 81125331 := by decide +kernel
theorem score600 : (∑ r ∈ Ico 600 800, points r) = 287473158 := by decide +kernel
theorem score700 : (∑ r ∈ Ico 700 800, points r) = 133441826 := by decide +kernel

theorem outside900 (i : Fin 17) :
    253036546 ≤ ∑ r ∈ Ico 900 1193 with groupIx r ≠ i, points r := by
  let A := (Ico 900 1193).filter fun r => groupIx r = i
  have inx {r : ℕ} (hr : r ∈ A) : r ∈ indices := by
    have hl := mem_Ico.mp (mem_filter.mp hr).1
    exact mem_Ico.mpr (by omega)
  have sub : A ⊆ Ico (802+23*i.val) (802+23*i.val+23) := by
    intro r hr
    have lv := group_index (inx hr)
    rw [(mem_filter.mp hr).2] at lv
    have := (mem_Ico.mp (inx hr)).1
    apply mem_Ico.mpr
    omega
  have est : A.card ≤ 23 := by
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub
  have b : (∑ r ∈ A, points r) ≤ 23 * 1246000 := by
    have m := sum_le_card_nsmul A points 1246000 (fun r hr => high_score (inx hr))
    rw [smul_eq_mul] at m
    exact m.trans (Nat.mul_le_mul_right _ est)
  have e := sum_filter_add_sum_filter_not (Ico 900 1193) (fun r => groupIx r = i) points
  rw [score900] at e
  unfold A at b
  change (∑ r ∈ Ico 900 1193 with groupIx r = i, points r) +
    (∑ r ∈ Ico 900 1193 with groupIx r ≠ i, points r) = 281694546 at e
  omega

theorem bandBudget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 1 ≤ r) (hi : r ≤ 1192) :
    points r * u^1200 ≤ 2000000000 * ∑ p ∈ band u r, Wide.cap u p := by
  have bound := exact_cap h hs su lo hi
  have cost := Nat.mul_le_mul_left 1000 bound
  have m := Nat.mul_le_mul_right (u^1200) (Nat.div_mul_le_self 999998000 (r+1))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  calc
    _ = 999998000 / (r+1) * (r+1) * u^1200 := by unfold points; ac_rfl
    _ ≤ 999998000 * u^1200 := m
    _ ≤ _ := by
      rw [← Nat.mul_assoc 1000,← Nat.mul_assoc 1000,← Nat.mul_assoc 1000] at cost
      rw [Nat.mul_left_comm (r+1),← Nat.mul_assoc 2000000000]
      exact cost

theorem rawBudget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (S U : Finset ℕ) (test : ℕ → Prop) [DecidablePred test]
    (limits : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 1192)
    (sub : ∀ r ∈ S, ∀ p ∈ band u r, p ∈ U ∧ test p) :
    (∑ r ∈ S, points r) * u^1200 ≤
      2000000000 * ∑ p : ↥U with test p.val, Wide.cap u p.val := by
  let f := fun p : ℕ => if test p then Wide.cap u p else 0
  have bij : (∑ p : ↥U with test p.val, Wide.cap u p.val) = ∑ p ∈ U, f p := by
    rw [sum_filter,sum_subtype U (p:=fun p => p ∈ U) (fun p => Iff.rfl)]
  rw [bij]
  have sub' : S.biUnion (band u) ⊆ U := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
    exact (sub r hr p hp).1
  have dis : (S : Set ℕ).PairwiseDisjoint (band u) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro p pa pb
    exact ne ((level pa).symm.trans (level pb))
  apply le_trans _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (f:=f) sub'))
  rw [sum_biUnion dis,sum_mul,mul_sum]
  apply sum_le_sum
  intro r hr
  apply (bandBudget h hs su (limits r hr).1 (limits r hr).2).trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro p hp
  unfold f
  rw [if_pos (sub r hr p hp).2]

theorem scaledBudget (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (S H U : Finset ℕ) (e : ℕ) (test : ℕ → Prop) [DecidablePred test]
    (limits : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 1192)
    (sub : ∀ r ∈ S, ∀ p ∈ band u r, p ∈ U ∧ test p)
    (inside : ∀ r ∈ H, r ∈ S ∧ e ≤ r)
    (bound : ∀ p ∈ U, 0 < p ∧ p ≤ u^1193) :
    (799 * (∑ r ∈ S, points r) + 200 * (∑ r ∈ H, points r)) * u^1200 ≤
      2000000000000 * ∑ p : ↥U with test p.val, scaled u e p.val := by
  have low := rawBudget h hs su S U test limits sub
  have high := rawBudget h hs su H U (fun p => test p ∧ u^e < p)
    (fun r hr => limits r (inside r hr).1) (by
      intro r hr p hp
      obtain ⟨mem,he⟩ := inside r hr
      obtain ⟨mp,mt⟩ := sub r mem p hp
      exact ⟨mp, mt, (Nat.pow_le_pow_right h.pos he).trans_lt (mem_band.mp hp).2.1⟩)
  have cost : 799 * (∑ p : ↥U with test p.val, Wide.cap u p.val) +
      200 * (∑ p : ↥U with test p.val ∧ u^e < p.val, Wide.cap u p.val) ≤
      1000 * (∑ p : ↥U with test p.val, scaled u e p.val) := by
    simp only [sum_filter, mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    obtain ⟨pp,hu⟩ := bound p.val p.property
    have enough : 10^12 ≤ u^1200/p.val := (Nat.le_div_iff_mul_le pp).mpr
      ((Nat.mul_le_mul_left _ hu).trans (Bigger h (by decide)))
    by_cases ht : test p.val <;> by_cases he : u^e < p.val <;>
      simp only [ht,he,scaled,Wide.cap,if_true,if_false,and_true,true_and,false_and] <;> omega
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

#print axioms scaledBudget
end E1189.Ten
