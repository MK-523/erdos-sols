import Geom11Graph
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


private theorem sq (x y : Nat) : x*y + y*x ≤ x*x+y*y := by
  rcases Nat.le_total x y with l|l
  · have a := Nat.mul_le_mul_right (y-x) l
    rw [Nat.mul_sub,Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left y l
    omega
  · have a := Nat.mul_le_mul_right (x-y) l
    rw [Nat.mul_sub,Nat.mul_sub] at a
    have b := Nat.mul_le_mul_left x l
    omega

private theorem cauchy (A : List α) (f : α → Nat) :
    S A f * S A f ≤ A.length*S A (fun x => f x * f x) := by
  have h : S A (fun x => S A (fun y => f x * f y + f x * f y)) ≤
      S A (fun x => S A (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => by
      simpa only [Nat.mul_comm (f y) (f x)] using sq (f x) (f y)
  have t : S A (fun x => f x * S A f) = S A f * S A f := by
    rw [← S_mul]
    exact S_eq fun x _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem order_two {w : Nat} (bp : 1≤b)
    (le : w*w≤b*(w+b*b)) : w*w≤4*(b*(b*b)) := by
  rw [Nat.mul_add b] at le
  by_cases low : w≤2*b
  · have e := Nat.mul_le_mul low low
    rw [Nat.mul_mul_mul_comm 2 b 2 b] at e
    have d := Nat.mul_le_mul_right (b*b) bp
    rw [Nat.one_mul] at d
    omega
  · have e := Nat.mul_le_mul_right w (show 2*b≤w by omega)
    rw [Nat.mul_assoc] at e
    omega

theorem inside (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (bp : 1≤b) :
    S D (wt I B)*S D (wt I B) ≤ 4*(b*(b*b)) := by
  have pair := pairs p s.gone r.nd r.cover
  rw [sAppend,sAppend,s.lb] at pair
  have e : S Y (wt I B) ≤ S Y (fun y => wt I B y * wt I B y) := by
    refine S_le fun y _ => ?_
    by_cases z : wt I B y=0
    · rw [z]; exact Nat.zero_le _
    · simpa using Nat.mul_le_mul_left (wt I B y) (show 1≤wt I B y by omega)
  have eq := cauchy D (wt I B)
  rw [r.lb] at eq
  exact order_two bp (Nat.le_trans eq (Nat.mul_le_mul_left _ (by omega)))

theorem balance {d : Nat} (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (hd : h+d=q+1) (u : deviation d I X Y ≤ F) :
    b*(q+1) ≤ h*X.length + F + S D (wt I B) ∧
    h*X.length ≤ b*(q+1) + F := by
  obtain ⟨f,_,le,fc⟩ := budget_of p s r hd u
  have deg : S D (wt I (B++X)) = b*(q+1) := by
    refine (S_eq (g:=fun _ => q+1) (fun y _ => wt_all p s.nd s.cover y)).trans ?_
    rw [S_const,r.lb]
  rw [swapWeight,sAppend,← swapWeight] at deg
  have loss : S X (fun _ => h) ≤ S X (fun x => wt (rev I) D x + f x) :=
    S_le fun x hx => (fc x hx).2
  have gain : S X (wt (rev I) D) ≤ S X (fun x => h+f x) :=
    S_le fun x hx => (fc x hx).1
  rw [S_const,S_add] at loss
  rw [S_add,S_const] at gain
  rw [sAppend] at le
  rw [Nat.mul_comm h X.length]
  omega

end Square.Geom
