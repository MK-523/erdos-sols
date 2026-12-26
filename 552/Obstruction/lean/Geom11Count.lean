import Geom11Base
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


theorem sMonoF (nA : A.Nodup) (nB : B.Nodup) (sub : A ⊆ B) (f g : α → Nat)
    (le : ∀ x ∈ A, f x ≤ g x) : S A f ≤ S B g :=
  Nat.le_trans (S_le le) (sMono nA nB sub g)

theorem oneTerm {x : α} (nA : A.Nodup) (hx : x ∈ A) (f : α → Nat) : f x ≤ S A f := by
  have e := sMono (by simp : [x].Nodup) nA (by simpa) f
  simpa [S] using e

theorem pairs (p : Plane q I) (nA : A.Nodup) (nC : C.Nodup) (all : ∀ y, y ∈ C) :
    S C (fun y => wt I A y * wt I A y) + A.length =
    S C (wt I A) + A.length*A.length := by
  have fst : S C (wt I A) = A.length*(q+1) := by
    rw [swapWeight]
    exact (S_eq (f:=wt (rev I) C) (g:=fun _ => q+1)
      (C:=A) (fun x _ => wt_all p.dual nC all x)).trans (S_const A _)
  have snd : S C (fun y => wt I A y * wt I A y) = A.length*(A.length+q) := by
    rw [← show S A (fun x => S (part C (I x)) (wt I A)) =
      S C (fun y => wt I A y * wt I A y) from partWeight (rev I) (wt I A) C A]
    refine (S_eq (g:=fun _ => A.length+q) ?_).trans (S_const _ _)
    intro x hx
    exact (project p.dual nC all nA x).trans (by rw [if_pos hx])
  rw [fst,snd,Nat.mul_add,Nat.mul_add _ q 1,Nat.mul_one]
  omega

theorem weighted (p : Plane q I) (nA : A.Nodup) (nC : C.Nodup) (all : ∀ y, y ∈ C)
    (nD : D.Nodup) {M : Nat} (f : β → Nat) (hf : ∀ y ∈ D, f y ≤ M) :
    S D (fun y => wt I A y * f y) ≤ S D f + M*(A.length*A.length) := by
  let e := fun y => wt I A y * wt I A y - wt I A y
  have z : S C e + S C (wt I A) = S C (fun y => wt I A y * wt I A y) := by
    rw [← S_add]
    refine S_eq fun y _ => ?_
    unfold e
    by_cases h : wt I A y = 0
    · rw [h]
    · exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left (wt I A y) (show 1 ≤ wt I A y by omega))
  have bound : S D e ≤ A.length*A.length := by
    have := pairs p nA nC all
    exact Nat.le_trans (sMono nD nC (fun {_} _ => all _) e) (by omega)
  have le : S D (fun y => wt I A y * f y) ≤ S D (fun y => f y + M*e y) := by
    refine S_le fun y hy => ?_
    let w := wt I A y
    have uw : w ≤ 1 + e y := by
      have aux : w = 0 ∨ w = 1 ∨ 2 ≤ w := by omega
      unfold e
      change w ≤ 1 + (w*w-w)
      rcases aux with h|h|h
      · omega
      · omega
      · have := Nat.mul_le_mul_left w h
        omega
    have t := Nat.mul_le_mul_right (f y) uw
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (e y)] at t
    exact Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hf y hy)) _)
  rw [S_add,S_mul] at le
  exact Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)

structure Partition (q b : Nat) (B X : List α) : Prop where
  nd : (B++X).Nodup
  cover : ∀ x, x ∈ B++X
  lb : B.length=b
  total : b+X.length = q*q+q+1

theorem Partition.missing {x : α} (s : Partition q b B X) (hx : x ∈ X) : x ∉ B :=
  fun hb => (List.nodup_append.mp s.nd).2.2 _ hb _ hx rfl

theorem Partition.gone (s : Partition q b B X) : B.Nodup := (List.nodup_append.mp s.nd).1
theorem Partition.kept (s : Partition q b B X) : X.Nodup := (List.nodup_append.mp s.nd).2.1

/-- A retained row or column is charged its absolute degree deviation. -/
def Budget (h F : Nat) (I : α → β → Prop) (B X : List α) (D : List β) : Prop :=
  ∃ f : α → Nat, (∀ x ∈ B, f x=0) ∧ S (B++X) f ≤ F ∧
    ∀ x ∈ X, wt (rev I) D x ≤ h + f x ∧ h ≤ wt (rev I) D x + f x

theorem total_weight (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (bt : b+t=h*(q+1)) :
    S D (wt I B) + t*(q+1) ≤ F + h*(q+b) := by
  obtain ⟨f,_,le,fc⟩ := u
  have deg : S D (wt I (B++X)) = b*(q+1) := by
    refine (S_eq (g:=fun _ => q+1) (fun y _ => wt_all p s.nd s.cover y)).trans ?_
    rw [S_const,r.lb]
  rw [swapWeight,sAppend,← swapWeight] at deg
  have loss : S X (fun _ => h) ≤ S X (fun x => wt (rev I) D x + f x) :=
    S_le fun x hx => (fc x hx).2
  rw [S_const,S_add] at loss
  rw [sAppend] at le
  have tot := congrArg (fun v => h*v) s.total
  rw [Nat.mul_add, Nat.mul_comm h X.length] at tot
  have eq := congrArg (fun v => v*(q+1)) bt
  rw [Nat.add_mul,Nat.mul_assoc h, Nat.add_mul (q) 1, Nat.one_mul, Nat.mul_add q,
    Nat.mul_one] at eq
  rw [Nat.mul_add h q b]
  rw [Nat.mul_add h, Nat.mul_add h, Nat.mul_add h, Nat.mul_one] at eq
  rw [Nat.mul_add h, Nat.mul_add h, Nat.mul_one] at tot
  omega

end Square.Geom
