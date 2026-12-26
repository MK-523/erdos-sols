import Charge11

namespace E552.Robust
open E552.Defect E552.Network E552.Pres
variable {N x y d a p t M : Nat} {G H : Rows} {E : List Nat}

theorem price (s : Simple N G) (h : Simple N H) (ug : UniqueCommon N G)
    (uh : UniqueCommon N H) (xb : x<N) :
    S (Minus H G x) (walks3 G x) ≤
      S (G x) (loss G H) + (Minus H G x).length * loss G H x +
        S (Minus H G x) (loss G H) := by
  have high : S (Minus H G x) (walks3 G x) ≤
      S (Minus H G x) (fun y => middle G H x y + loss G H x + loss G H y) :=
    S_le fun y hy => endpoints s h ug xb ((diff h s).bound x xb y hy) hy
  rw [S_add,S_add,S_const] at high
  have := charge s h uh xb
  omega

theorem global_price (s : Simple N G) (h : Simple N H) (ug : UniqueCommon N G)
    (uh : UniqueCommon N H) (deg : ∀ i, i<N → (G i).length=d)
    (ceil : ∀ i, i<N → (Minus H G i).length≤M) :
    S (V N) (fun x => S (Minus H G x) (walks3 G x)) ≤
      (d+2*M)*edits N G H := by
  have high := S_le (C:=V N) fun x hx => price s h ug uh (validV _ x hx)
  rw [S_add,S_add,weighted s (validV N),weighted (diff h s) (validV N)] at high
  refine Nat.le_trans high ?_
  unfold edits
  rw [← S_add,← S_add,← S_mul]
  refine S_le fun x hx => ?_
  have xb := validV _ _ hx
  rw [hits_all s xb,hits_all (diff h s) xb,deg x xb,Nat.mul_comm (loss G H x) d,
    Nat.mul_comm (loss G H x) (Minus H G x).length,Nat.add_mul,Nat.mul_assoc 2]
  have := Nat.mul_le_mul_right (loss G H x) (ceil x xb)
  omega

theorem demand (s : Simple N G) (h : Simple N H) (xb : x<N)
    (low : (G x).length+p ≤ (H x).length)
    (rare : (fewWalks N t G x).length≤a) :
    (t+1)*(p-a) ≤ S (Minus H G x) (walks3 G x) := by
  let C := (Minus H G x).filter fun i => decide (i ∉ fewWalks N t G x)
  have nd := (diff h s).nodup x xb
  have sub : Minus H G x ⊆ C ++ fewWalks N t G x := by
    intro i hi
    by_cases e : i ∈ fewWalks N t G x
    · exact List.mem_append.mpr (.inr e)
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩))
  have bound := nd.length_le_of_subset sub
  rw [List.length_append] at bound
  have add := changes s h xb
  unfold loss at add
  have card : p-a≤C.length := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left (t+1) card)
  rw [Nat.mul_comm,← S_const]
  have val : S C (fun _ => t+1) ≤ S C (walks3 G x) := by
    refine S_le fun i hi => ?_
    obtain ⟨edge,out⟩ := List.mem_filter.mp hi
    have ne := of_decide_eq_true out
    exact Nat.lt_of_not_ge fun le => ne
      (mem_fewWalks.mpr ⟨(diff h s).bound x xb i edge,le⟩)
  refine Nat.le_trans val ?_
  rw [S_sub (show C.Nodup from List.filter_sublist.nodup nd) nd List.filter_sublist.subset]
  exact S_le fun _ _ => by split <;> omega

end E552.Robust
#print axioms E552.Robust.global_price
