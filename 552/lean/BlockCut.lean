import BlockMax

namespace E552.Block
open E552.Defect
variable {N m g Q : Nat} {G R M : Rows} {U : List Nat}

private theorem bound_sum (nd : U.Nodup) (A : List Nat) :
    S U (fun i => if i ∈ A then 1 else 0) ≤ A.length := by
  rw [S_mem]
  exact (List.filter_sublist.nodup nd).length_le_of_subset
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private theorem missing {A B : List Nat} (na : A.Nodup) (nb : B.Nodup) (ab : A ⊆ B) :
    (B.filter fun y => decide (y ∉ A)).length + A.length = B.length := by
  have e : S B (fun y => if y ∈ A then 1 else 0) = A.length := by
    rw [← S_sub na nb ab (fun _ => 1),S_const,Nat.mul_one]
  have h := S_filter B (fun y => decide (y ∉ A)) (fun _ => 1)
  rw [S_const,Nat.mul_one] at h
  rw [h,← e,← S_add]
  conv => rhs; rw [← Nat.mul_one B.length,← S_const]
  exact S_eq fun y _ => by by_cases z : y ∈ A <;> simp [z]

/-- Every internal edge among the unsaturated vertices is either used or
    forbidden from one of its two ends. -/
theorem inside (s : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    (sub : ∀ x, x<N → R x ⊆ G x) (nd : ∀ x, x<N → (R x).Nodup)
    (lo : ∀ x, x<N → Q*g ≤ Q*(R x).length + g)
    (ok : Eligible N m R M) (mx : Maximal N m R M)
    (nu : U.Nodup) (bu : Valid N U) (low : ∀ x ∈ U, (M x).length < m) :
    Q*S U (hits G U) ≤ U.length*(Q*m+g+g) := by
  let L := fun x => (G x).filter fun y => decide (y ∉ R x)
  let B := fun x i => if i ∈ L x then 1 else 0
  let A := fun x i => if i ∈ M x then 1 else 0
  have inside' : S U (hits G U) ≤ S U (fun x =>
      S U (A x) + S U (B x) + S U (fun y => B y x)) := by
    refine S_le fun x hx => ?_
    rw [hits_eq,← S_add,← S_add]
    refine S_le fun y hy => ?_
    by_cases e : y ∈ G x
    · have es := s.symm x (bu x hx) y e
      by_cases r : y ∈ R x
      · by_cases r' : x ∈ R y
        · have h := mx x (bu x hx) y (bu y hy) (low x hx) (low y hy) r r'
          simp only [A,if_pos h,if_pos e]
          omega
        · have h : x ∈ L y := List.mem_filter.mpr ⟨es,decide_eq_true r'⟩
          simp only [B,if_pos h,if_pos e]
          omega
      · have h : y ∈ L x := List.mem_filter.mpr ⟨e,decide_eq_true r⟩
        simp only [B,if_pos h,if_pos e]
        omega
    · rw [if_neg e]
      exact Nat.zero_le _
  rw [S_add,S_add,← S_swap U U B,← S_add,← S_add] at inside'
  apply Nat.le_trans (Nat.mul_le_mul_left Q inside')
  rw [← S_const,← S_mul]
  refine S_le fun x hx => ?_
  have xb := bu x hx
  have em : S U (A x) ≤ m := Nat.le_trans (bound_sum nu (M x)) (ok.2.2 x xb)
  have el : S U (B x) ≤ (L x).length := bound_sum nu (L x)
  have l : (L x).length + (R x).length = g :=
    (missing (nd x xb) (s.nodup x xb) (sub x xb)).trans (deg x xb)
  have h := congrArg (fun t => Q*t) l
  rw [Nat.mul_add] at h
  have := lo x xb
  have := Nat.mul_le_mul_left Q em
  have := Nat.mul_le_mul_left Q el
  rw [Nat.mul_add,Nat.mul_add]
  omega

end E552.Block
