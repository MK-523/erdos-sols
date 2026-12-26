import BlockBase
import BalancedMarkov

namespace E552.Block
open E552.Defect E552.Diam E552.PosSpec E552.Balanced

variable {N x q c a m i j : Nat} {G : Rows} {F E : List Nat}

private theorem symmetric (G : Rows) (ib : i<N) (jb : j<N) :
    overlap N G i j = overlap N G j i := by
  have s := simple_D N G
  rw [overlap,overlap,hits_row s jb (s.nodup _ ib) (s.bound _ ib),hits_eq]

private theorem app (A B : List Nat) (f : Nat → Nat) : S (A++B) f = S A f + S B f := by
  simp [S]

private theorem step (ok : E ⊆ permits N G q a x F) :
    S E (fun i => S F (fun j => overlap N G j i)) ≤
      E.length*(65536*q*q*(a+1)^2*F.length) := by
  rw [← S_const]
  refine S_le fun i hi => ?_
  by_cases e : F.length=0
  · rw [List.length_eq_zero_iff.mp e]
    exact Nat.zero_le _
  have b := (permits_iff.mp (ok hi)).2.2.2
  rw [show max F.length 1=F.length by omega] at b
  exact b

private theorem increase (s : Simple N G) (hx : x<N) (sub : F ⊆ G x)
    (ok : E ⊆ permits N G q a x F) (c : Nat) :
    cost N G c (F++E) ≤ cost N G c F +
      E.length*(65536*q*q*(a+1)^2*F.length) +
      E.length*(65536*q*q*(a+1)^2*F.length) + E.length*(E.length*c) := by
  unfold cost
  simp only [app,S_add]
  conv => rhs; rw [Nat.add_assoc]
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ?_) (Nat.add_le_add ?_ ?_)
  · refine Nat.le_trans ?_ (step ok)
    refine S_le fun i hi => S_le fun j hj => ?_
    have ib := s.bound x hx i (permits_iff.mp (ok hi)).1
    have jb := s.bound x hx j (sub hj)
    rw [symmetric G ib jb]
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_right _ _
  · rw [S_swap]
    refine Nat.le_trans ?_ (step ok)
    refine S_le fun i _ => S_le fun j _ => ?_
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_right _ _
  · rw [← S_const]
    refine S_le fun i _ => ?_
    rw [← S_const]
    refine S_le fun j _ => ?_
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _

private theorem calc_add (A b n c : Nat) :
    (A*(n*n) + b*c*n) + b*(A*n) + b*(A*n) + b*(b*c)
      ≤ A*((n+b)*(n+b)) + b*c*(n+b) := by
  rw [Nat.add_mul n b,Nat.mul_add n n,Nat.mul_add b n,Nat.mul_add A,Nat.mul_add A (n*n),
    Nat.mul_add A (b*n), Nat.mul_add (b*c)]
  have h₁ : A*(n*b) = b*(A*n) := by ac_rfl
  have h₂ : A*(b*n) = b*(A*n) := by ac_rfl
  have h₃ : b*c*b=b*(b*c) := by ac_rfl
  omega

theorem extend (s : Simple N G) (hx : x<N) (sub : F ⊆ G x)
    (ok : E ⊆ permits N G q a x F)
    (prev : cost N G c F ≤ 65536*q*q*(a+1)^2*(F.length*F.length) + m*c*F.length)
    (len : E.length=m) :
    cost N G c (F++E) ≤ 65536*q*q*(a+1)^2*((F++E).length*(F++E).length) +
      m*c*(F++E).length := by
  have b := increase s hx sub ok c
  rw [len] at b
  rw [List.length_append,len]
  refine Nat.le_trans b (Nat.le_trans ?_ (calc_add _ _ _ _))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right prev _) _) _

end E552.Block
