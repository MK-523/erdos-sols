import TenBudgetScores

noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u s : ℕ}

theorem bigLimit (h : Huge u) (p : ℕ) (hp : p ∈ Wide.pool u) : 0 < p ∧ p ≤ u^1193 :=
  ⟨(prime_range h ⟨p,hp⟩).1.pos,(prime_range h ⟨p,hp⟩).2.2⟩

theorem totalR (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) :
    186 * u^1200 ≤ 1000 * ∑ p : Big u, topR p := by
  have b := scaledBudget h hs su indices (Ico 900 1193) (Wide.pool u) 900 (fun _ => True)
    (fun r hr => by have := mem_Ico.mp hr; omega)
    (fun r hr p hp => ⟨contains h hr hp,trivial⟩)
    (by
      intro r hr
      have := mem_Ico.mp hr
      exact ⟨mem_Ico.mpr (by omega),this.1⟩)
    (bigLimit h)
  rw [total_score,score900] at b
  simp only [filter_true_of_mem (fun _ _ => trivial)] at b
  unfold topR Big
  omega

theorem outsideR (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) (i : Fin 17) :
    172 * u^1200 ≤ 1000 * ∑ p : Big u with side p ≠ i, topR p := by
  have b := scaledBudget h hs su (indices.filter (fun r => groupIx r ≠ i))
    ((Ico 900 1193).filter (fun r => groupIx r ≠ i)) (Wide.pool u) 900
    (fun p => groupIx (Nat.log u (p-1)) ≠ i)
    (fun r hr => by have := mem_Ico.mp (mem_filter.mp hr).1; omega)
    (by
      intro r hr p hp
      obtain ⟨mr,ne⟩ := mem_filter.mp hr
      rw [level hp]
      exact ⟨contains h mr hp,ne⟩)
    (by
      intro r hr
      obtain ⟨mr,ne⟩ := mem_filter.mp hr
      have := mem_Ico.mp mr
      exact ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),ne⟩,this.1⟩)
    (bigLimit h)
  have m := Nat.mul_le_mul_right (u^1200) (Nat.add_le_add
    (Nat.mul_le_mul_left 799 (outside_score i))
    (Nat.mul_le_mul_left 200 (outside900 i)))
  have est := m.trans b
  unfold topR side Big
  omega

theorem totalT (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) :
    77 * u^1200 ≤ 1000 * ∑ p : Big u with u^1002 < p.val, scaled u 1100 p.val := by
  have b := scaledBudget h hs su (Ico 1002 1193) (Ico 1100 1193) (Wide.pool u) 1100
    (fun p => u^1002 < p)
    (fun r hr => by have := mem_Ico.mp hr; omega)
    (by
      intro r hr p hp
      have := mem_Ico.mp hr
      have mr : r ∈ indices := mem_Ico.mpr (by omega)
      exact ⟨contains h mr hp,(Nat.pow_le_pow_right h.pos this.1).trans_lt (mem_band.mp hp).2.1⟩)
    (by
      intro r hr
      have := mem_Ico.mp hr
      exact ⟨mem_Ico.mpr (by omega),this.1⟩)
    (bigLimit h)
  rw [score1002,score1100] at b
  unfold Big
  omega

theorem totalQ (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u) :
    128 * u^1200 ≤ 1000 * ∑ q : Mid u, scaled u 700 q.val := by
  have b := scaledBudget h hs su (Ico 600 800) (Ico 700 800) (medium u) 700
    (fun _ => True)
    (fun r hr => by have := mem_Ico.mp hr; omega)
    (by
      intro r hr p hp
      obtain ⟨hl,hu⟩ := mem_Ico.mp hr
      obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hi.trans
        (Nat.pow_le_pow_right h.pos hu))),pr,(Nat.pow_le_pow_right h.pos hl).trans_lt lo⟩,trivial⟩)
    (by
      intro r hr
      have := mem_Ico.mp hr
      exact ⟨mem_Ico.mpr (by omega),this.1⟩)
    (by
      intro p hp
      obtain ⟨pr,_,hi⟩ := q_range (u:=u) ⟨p,hp⟩
      exact ⟨pr.pos,hi.trans (Nat.pow_le_pow_right h.pos (by decide))⟩)
  rw [score600,score700] at b
  simp only [filter_true_of_mem (fun _ _ => trivial)] at b
  unfold Mid
  omega

#print axioms totalQ
#print axioms outsideR
end E1189.Ten
