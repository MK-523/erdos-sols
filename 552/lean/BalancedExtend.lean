import BalancedMarkov

namespace E552.Balanced
open E552.Batch
open E552.Defect E552.Diam E552.PosSpec
variable {q N g k x v i j a t : Nat} {G F : Rows} {L : List Nat}

private theorem symmetric (G : Rows) (ib : i<N) (jb : j<N) :
    overlap N G i j = overlap N G j i := by
  have s := simple_D N G
  rw [overlap,overlap,hits_row s jb (s.nodup _ ib) (s.bound _ ib),hits_eq]

theorem add_permitted (s : Simple N G) (hx : x<N) (sub : L ⊆ G x)
    (prev : cost N G L ≤ 65536*q*q*(a+1)^2*(L.length*L.length))
    (ok : i ∈ permits N G q a x L) :
    cost N G (i::L) ≤ 65536*q*q*(a+1)^2*((i::L).length*(i::L).length) := by
  obtain ⟨gi,out,_,step⟩ := permits_iff.mp ok
  have ib := s.bound x hx i gi
  have eq : cost N G (i::L) = cost N G L + stepCost N G L i + stepCost N G L i := by
    have left : S L (fun j => if i=j then 0 else overlap N G i j) = stepCost N G L i := by
      refine S_eq fun j hj => ?_
      rw [if_neg (show i≠j from fun e => out (e.symm ▸ hj))]
      exact symmetric G ib (s.bound x hx j (sub hj))
    have right : S L (fun j => if j=i then 0 else overlap N G j i) = stepCost N G L i := by
      refine S_eq fun j hj => ?_
      exact if_neg (show j≠i from fun e => out (e ▸ hj))
    unfold cost
    simp only [S_cons,S_add,if_true,Nat.zero_add,left,right]
    omega
  rw [eq,List.length_cons]
  by_cases em : L.length = 0
  · rw [List.length_eq_zero_iff.mp em]
    simp [cost,S,stepCost]
  rw [show max L.length 1 = L.length by omega] at step
  rw [Nat.add_mul L.length, Nat.one_mul,
    Nat.mul_add L.length, Nat.mul_one, Nat.mul_add (65536*q*q*(a+1)^2),
    Nat.mul_add (65536*q*q*(a+1)^2), Nat.mul_add (65536*q*q*(a+1)^2)]
  omega

end E552.Balanced
