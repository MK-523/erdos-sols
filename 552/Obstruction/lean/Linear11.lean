import Mass11

namespace E552.Robust
open E552.Defect E552.Network E552.Pres
variable {k c B p z f : Nat} {G H : Rows}

private theorem scale (cp : 1≤c) (big : 418*c^2≤k)
    (many : 9*k^2≤10*z)
    (cost : z*(c*k) ≤ 2*((k-c+2*(k+2*(c+1)))*f)) :
    c*k^2 ≤ 7*f := by
  have cc := Nat.mul_le_mul_right c cp
  rw [Nat.one_mul,←Nat.pow_two] at cc
  have high := Nat.mul_le_mul_right f (show 10*(k-c+2*(k+2*(c+1)))≤31*k by omega)
  rw [Nat.mul_assoc 10,Nat.mul_assoc 31] at high
  have times := Nat.mul_le_mul_right (c*k) many
  rw [Nat.mul_assoc 9,Nat.mul_left_comm (k^2) c,←Nat.mul_assoc c (k^2) k,
    Nat.mul_assoc 10] at times
  apply Nat.le_of_mul_le_mul_right _ (show 0<k by omega)
  rw [Nat.mul_assoc 7,Nat.mul_comm f k]
  omega

/-- The required number of deletions grows linearly with the loss.
The expression edits counts ordered pairs. -/
theorem linear (s : Simple (k^2) G) (ug : UniqueCommon (k^2) G)
    (deg : ∀ i, i<k^2 → (G i).length=k-c)
    (cl : Frame.Classes (k^2) (k-c) (2*(c-B)) G)
    (big : 418*c^2 ≤ k) (gap : 4*B+2*p+3≤c)
    (h : Simple (k^2) H) (uh : UniqueCommon (k^2) H)
    (low : ∀ i, i<k^2 → k-p ≤ (H i).length) :
    c*k^2 ≤ 7*edits (k^2) G H := by
  have cc := Nat.mul_le_mul_right c (show 1≤c by omega)
  rw [Nat.one_mul,←Nat.pow_two] at cc
  obtain ⟨C,F,W,_,lc,_,vl,_,_,_,err⟩ := Frame.full_coverage cl (by omega) big
  let E := Frame.exceptional (k^2) C F W
  let A := (V (k^2)).filter fun x => decide (x∉E)
  have many : 9*k^2≤10*A.length := by
    have sub : V (k^2) ⊆ A ++ E := by
      intro i hi
      by_cases e : i ∈ E
      · exact List.mem_append.mpr (.inr e)
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩))
    have bound := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,List.length_append] at bound
    change 209*E.length ≤ 2*k^2 at err
    omega
  have cap := Reg.square_upper (k:=k) (a:=c) (by omega) h uh
    (fun i hi => Nat.le_trans (Nat.sub_le_sub_left (show p≤c by omega) k) (low i hi))
  have ceil (i) (hi : i<k^2) : (Minus H G i).length≤k+2*(c+1) :=
    Nat.le_trans List.filter_sublist.length_le (Nat.le_of_lt (cap i hi))
  apply scale (by omega) big many
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 (global_price s h ug uh deg ceil))
  rw [← S_const,← S_mul]
  have step : S A (fun _ => c*k) ≤
      S A (fun x => 2*S (Minus H G x) (walks3 G x)) := by
    refine S_le fun i hi => ?_
    obtain ⟨vb,out⟩ := List.mem_filter.mp hi
    have ib := validV _ _ vb
    obtain ⟨L,nd,bd,used,meet⟩ :=
      Frame.remainder s ib vl (of_decide_eq_true out)
    rw [lc] at used meet
    exact mass s ug deg h ib (low i ib) gap big nd bd used meet
  refine Nat.le_trans step ?_
  rw [S_sub (show A.Nodup from List.filter_sublist.nodup List.nodup_range)
    List.nodup_range List.filter_sublist.subset]
  exact S_le fun _ _ => by split <;> omega

end E552.Robust
#print axioms E552.Robust.linear
