import TenBaselineBand
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain Chain.Digits
open scoped Classical
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {u s : ℕ}

private theorem first_eq_sum (f : ℕ → ℕ → Finset ℕ) {ps : List ℕ} (ok : ps.Nodup) :
    Digits.first f ps = ∑ p ∈ ps.toFinset, reciprocal (f p 0) / (p:ℚ) := by
  induction ps with
  | nil => simp [Digits.first]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    rw [Digits.first,ih tail,List.toFinset_cons,sum_insert (by simpa using fresh),add_comm]

private theorem tariff (H : ℚ) (p : 0 ≤ H) :
    570 * H ≤ ∑ r ∈ Icc 10 599, (if 60 ≤ r then (975/1000:ℚ) else 900/1000) * H := by
  have sub : (Icc 60 599 : Finset ℕ) ⊆ Icc 10 599 :=
    fun r hr => mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp hr).1, (mem_Icc.mp hr).2⟩
  have extra : (∑ _r ∈ Icc 60 599, 75/1000 * H) ≤
      ∑ r ∈ Icc 10 599, (if 60 ≤ r then (75/1000:ℚ) else 0) * H := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => by split <;> linarith))
    apply sum_le_sum
    intro r hr
    rw [if_pos (mem_Icc.mp hr).1]
  have eq : (∑ r ∈ Icc 10 599, (if 60 ≤ r then (975/1000:ℚ) else 900/1000) * H) =
      (∑ _r ∈ Icc 10 599, 900/1000 * H) +
      ∑ r ∈ Icc 10 599, (if 60 ≤ r then (75/1000:ℚ) else 0) * H := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    split <;> ring
  rw [eq,sum_const,Nat.card_Icc,nsmul_eq_mul]
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul] at extra
  norm_num at extra ⊢
  linarith only [extra,p]

theorem baselineTen (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) : 570 * harmonic u ≤
      Digits.baseline (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) := by
  let B := WideBase.ns a.E (u^600)
  let f := fun p => prefixWeight a p / (p:ℚ)
  let A := Icc 10 599
  have incl : A.biUnion (retained a) ⊆ B.toFinset := by
    intro p hp
    obtain ⟨r,hr,inr⟩ := mem_biUnion.mp hp
    obtain ⟨_,hi⟩ := mem_Icc.mp hr
    obtain ⟨pr,_,le⟩ := mem_band.mp (mem_filter.mp inr).1
    exact List.mem_toFinset.mpr (WideBase.mem_ns.mpr
      ⟨pr,le.trans (Nat.pow_le_pow_right h.pos (Nat.succ_le_succ hi)),(mem_filter.mp inr).2⟩)
  have dis : (A : Set ℕ).PairwiseDisjoint (retained a) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hi hj
    exact ne ((level (mem_filter.mp hi).1).symm.trans (level (mem_filter.mp hj).1))
  have sub : ∑ p ∈ A.biUnion (retained a), f p ≤ ∑ p ∈ B.toFinset, f p :=
    sum_le_sum_of_subset_of_nonneg incl (fun p _ _ =>
      div_nonneg (Digits.nonnegative _) (Nat.cast_nonneg _))
  rw [sum_biUnion dis] at sub
  rw [Digits.baseline,first_eq_sum _ (WideBase.order _ _).nodup]
  change 570 * harmonic u ≤ ∑ p ∈ B.toFinset, f p
  apply le_trans (tariff _ (harm_nonneg _))
  apply le_trans _ sub
  apply sum_le_sum
  intro r hr
  exact retainedWeight h hs su a (mem_Icc.mp hr).1 (mem_Icc.mp hr).2

#print axioms baselineTen
end E1189.Ten
