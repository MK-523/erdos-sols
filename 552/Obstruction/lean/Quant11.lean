import Quota11
import Impact11
namespace E552.Robust
open E552.Defect E552.Network E552.Pres
variable {N x y d a p t M k c B : Nat} {G H : Rows} {E : List Nat}

/-- Count the cost of destroying every length-three walk at each added edge. -/
theorem separation (s : Simple N G) (h : Simple N H) (ug : UniqueCommon N G)
    (uh : UniqueCommon N H) (deg : ∀ i, i<N → (G i).length=d)
    (low : ∀ i, i<N → d+p ≤ (H i).length)
    (ceil : ∀ i, i<N → (Minus H G i).length≤M)
    (rare : ∀ x, x<N → x∉E → (fewWalks N t G x).length≤a) :
    (N-E.length)*((t+1)*(p-a)) ≤ (d+2*M)*edits N G H := by
  let V' := (V N).filter fun x => decide (x∉E)
  have card : N-E.length ≤ V'.length := by
    have sub : V N ⊆ V' ++ E := by
      intro i hi
      by_cases e : i ∈ E
      · exact List.mem_append.mpr (.inr e)
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩))
    have bound := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,List.length_append] at bound
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ card)
  refine Nat.le_trans ?_ (global_price s h ug uh deg ceil)
  rw [← S_const]
  have step : S V' (fun _ => (t+1)*(p-a)) ≤
      S V' (fun x => S (Minus H G x) (walks3 G x)) := by
    refine S_le fun i hi => ?_
    obtain ⟨vb,out⟩ := List.mem_filter.mp hi
    have ib := validV _ _ vb
    exact demand s h ib (by rw [deg i ib]; exact low i ib)
      (rare i ib (of_decide_eq_true out))
  refine Nat.le_trans step ?_
  rw [S_sub (show V'.Nodup from List.filter_sublist.nodup List.nodup_range)
    List.nodup_range List.filter_sublist.subset]
  exact S_le fun _ _ => by split <;> omega

theorem frame_distance (s : Simple (k^2) G) (h : Simple (k^2) H)
    (ug : UniqueCommon (k^2) G) (uh : UniqueCommon (k^2) H)
    (deg : ∀ i, i<k^2 → (G i).length=k-c)
    (cl : Frame.Classes (k^2) (k-c) (2*(c-B)) G)
    (bc : B<c) (big : 418*c^2 ≤ k)
    (wide : 3*c^2+4*c+(2*c+2)*t<k)
    (low : ∀ i, i<k^2 → k-c+p ≤ (H i).length) :
    (k^2-4*c^2*k)*((t+1)*(p-(2*B+1))) ≤
      (k-c+2*(k+2*(c+1)))*edits (k^2) G H := by
  obtain ⟨C,F,W,nc,lc,_,vl,_,_,err,_⟩ := Frame.full_coverage cl (by omega) big
  have rare (x) (xb : x<k^2) (ok : x∉Frame.exceptional (k^2) C F W) :
      (fewWalks (k^2) t G x).length≤2*B+1 := by
    obtain ⟨L,nd,bd,used,meet⟩ := Frame.remainder s xb vl ok
    rw [lc] at used meet
    exact Reserve.quota s ug deg xb wide (Nat.le_of_lt bc) nd bd used meet
  have cap := Reg.square_upper (k:=k) (a:=c) (by omega) h uh
    (fun i hi => Nat.le_trans (Nat.le_add_right _ p) (low i hi))
  have ceil (i) (hi : i<k^2) : (Minus H G i).length≤k+2*(c+1) :=
    Nat.le_trans List.filter_sublist.length_le (Nat.le_of_lt (cap i hi))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left err (k^2)))
    (separation s h ug uh deg low ceil rare)

end E552.Robust
#print axioms E552.Robust.separation
#print axioms E552.Robust.frame_distance
