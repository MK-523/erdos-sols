import RegBase

namespace E552.Reg
open E552.Defect

/-- Count the ordered incidences of R that disappear in T.
    Deleting one undirected edge costs two ordered incidences. -/
def diff (n : Nat) (R T : Rows) : Nat :=
  S (V n) (fun i => ((R i).filter (fun j => decide (j ∉ T i))).length)

variable {n x a : Nat} {R T U : Rows}

private def indicator (R T : Rows) (i j : Nat) : Nat :=
  if j ∈ R i ∧ j ∉ T i then 1 else 0

private theorem diff_sum (s : Simple n R) (T : Rows) :
    diff n R T = S (V n) (fun i => S (V n) (indicator R T i)) := by
  refine S_eq fun i hi => ?_
  have e := S_filter (R i) (fun j => decide (j ∉ T i)) (fun _ => 1)
  simp only [S_const,Nat.mul_one,decide_eq_true_eq] at e
  rw [e,row_sum s (List.mem_range.mp hi)]
  refine S_eq fun j _ => ?_
  by_cases h : j ∈ R i <;> simp [indicator,h]

theorem diff_self (n : Nat) (R : Rows) : diff n R R = 0 := by
  calc
    _ = S (V n) (fun _ => 0) := by
      refine S_eq fun i _ => ?_
      exact List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun j h =>
        fun e => of_decide_eq_true e h)
    _ = 0 := by rw [S_const,Nat.mul_zero]

theorem diff_triangle (s : Simple n R) (t : Simple n T) (_u : Simple n U) :
    diff n R U ≤ diff n R T + diff n T U := by
  rw [diff_sum s,diff_sum s,diff_sum t,← S_add]
  refine S_le fun i _ => ?_
  rw [← S_add]
  refine S_le fun j _ => ?_
  by_cases h : j ∈ T i <;> by_cases r : j ∈ R i <;> by_cases u : j ∈ U i <;>
    simp [indicator,h,r,u]

private theorem tick_sum (hx : x < n) :
    S (V n) (fun i => if i = x then 1 else 0) = 1 := by
  have sub : [x] ⊆ V n := by
    intro i hi
    exact List.mem_range.mpr ((List.mem_singleton.mp hi).symm ▸ hx)
  simpa [S_const] using
    (S_sub (by simp : [x].Nodup) List.nodup_range sub (fun _ => 1)).symm

private theorem pair_tick (hx : x < n) (ha : a < n) :
    S (V n) (fun i => S (V n) (fun j => if i = x ∧ j = a then 1 else 0)) = 1 := by
  conv => rhs; rw [← tick_sum hx]
  refine S_eq fun i _ => ?_
  by_cases e : i = x
  · simpa [e] using tick_sum ha
  · simp [e,S_const]

theorem diff_one (s : Simple n R) (hx : x < n) (ha : a < n)
    (preserved : ∀ i, i < n → ∀ j ∈ R i, Dist i j x a → j ∈ T i) :
    diff n R T ≤ 2 := by
  rw [diff_sum s,show 2 = 1+1 from rfl]
  conv => rhs; lhs; rw [← pair_tick hx ha]
  conv => rhs; rhs; rw [← pair_tick ha hx]
  rw [← S_add]
  refine S_le fun i hi => ?_
  rw [← S_add]
  refine S_le fun j _ => ?_
  unfold indicator
  split
  · next h =>
      have nd : ¬ Dist i j x a := fun e => h.2 (preserved i (List.mem_range.mp hi) j h.1 e)
      unfold Dist at nd
      split <;> split <;> grind
  · exact Nat.zero_le _

theorem diff_balance (s : Simple n R) (t : Simple n T) :
    diff n R T + Vol n T = diff n T R + Vol n R := by
  rw [diff_sum s,diff_sum t]
  unfold Vol
  rw [← S_add,← S_add]
  refine S_eq fun i hi => ?_
  have ib := List.mem_range.mp hi
  rw [← hits_all t ib,← hits_all s ib,hits_eq,hits_eq,← S_add,← S_add]
  refine S_eq fun j _ => ?_
  by_cases r : j ∈ R i <;> by_cases w : j ∈ T i <;> simp [indicator,r,w]

#print axioms E552.Reg.diff_self
#print axioms E552.Reg.diff_triangle
#print axioms E552.Reg.diff_one
#print axioms E552.Reg.diff_balance
end E552.Reg
