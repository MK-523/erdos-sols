import Geom11Near
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


set_option maxHeartbeats 1500000 in
/-- Integer mixing by squaring (q+1)·r−n−t(q+1)·1_Y. -/
private theorem amgm (x y : Nat) : x*y + y*x ≤ x*x+y*y := by
  rcases Nat.le_total x y with l|l
  · have a := Nat.mul_le_mul_right (y-x) l
    rw [Nat.mul_sub,Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left y l
    omega
  · have a := Nat.mul_le_mul_right (x-y) l
    rw [Nat.mul_sub,Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left x l
    omega

theorem mix {n : Nat} (p : Plane q I) (nx : X.Nodup) (ny : Y.Nodup)
    (sx : X.length=n) (sy : Y.length=n) (nC : C.Nodup) (all : ∀ y, y ∈ C)
    (sz : C.length=q*q+q+1) (ht : q≤t*t) (tp : 0<t) :
    (q+1)*S Y (wt I X) ≤ n*n+t*(q+1)*n := by
  let Q := q+1
  let w := wt I X
  have first : S C w = n*Q := by
    unfold w
    rw [swapWeight]
    exact (S_eq (g:=fun _ => Q) (fun x _ => wt_all p.dual nC all x)).trans
      (by rw [S_const,sx])
  have second : S C (fun y => w y * w y) = n*q+n*n := by
    have e := pairs p nx nC all
    change S C (fun y => w y * w y) + X.length = S C w + X.length*X.length at e
    rw [sx,first] at e
    unfold Q at e
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  have ineq : S C (fun y => (2*n*Q)*w y + (2*t*(Q*Q))*(if y ∈ Y then w y else 0)) ≤
      S C (fun y => n*n + (2*n*(t*Q) + t*t*(Q*Q))*(if y ∈ Y then 1 else 0)
        + (Q*Q)*(w y*w y)) := by
    refine S_le fun y _ => ?_
    by_cases hy : y ∈ Y
    · rw [if_pos hy,if_pos hy,Nat.mul_one]
      have h := amgm (n+t*Q) (Q*w y)
      simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add] at h ⊢
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h ⊢
      omega
    · rw [if_neg hy,if_neg hy,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
      have h := amgm n (Q*w y)
      simp only [Nat.two_mul,Nat.add_mul] at h ⊢
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h ⊢
      omega
  have yc : Y⊆C := fun {_} _ => all _
  rw [S_add,S_mul,S_mul,← restrict ny nC yc w,first,
    S_add,S_add,S_const,S_mul,S_mul,second,
    ← restrict ny nC yc (fun _ => 1),S_const,Nat.mul_one,sy] at ineq
  have lc : C.length≤Q*Q := by unfold Q; rw [sz,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega
  have vol := Nat.mul_le_mul_right (n*n) lc
  have adj := Nat.mul_le_mul_left (Q*Q) (Nat.mul_le_mul_left n ht)
  change Q*S Y w ≤ n*n+t*Q*n
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*t*Q from
    Nat.mul_pos (Nat.mul_pos (by decide) tp) (Nat.succ_pos _))
  simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add] at ineq ⊢
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at ineq vol adj ⊢
  omega

end Square.Geom
