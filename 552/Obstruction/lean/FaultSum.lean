import FaultPlane
namespace Square.Fault
variable {α β : Type}
def S (C : List α) (f : α → Nat) := (C.map f).sum

theorem S_cons (x : α) (C : List α) (f : α → Nat) :
    S (x::C) f = f x + S C f := by simp [S]

theorem S_const (C : List α) (n : Nat) :
    S C (fun _ => n) = C.length * n := by
  induction C with
  | nil => simp [S]
  | cons x C ih => rw [S_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem S_add (C : List α) (f g : α → Nat) :
    S C (fun x => f x + g x) = S C f + S C g := by
  induction C with
  | nil => rfl
  | cons x C ih => rw [S_cons, ih, S_cons, S_cons]; omega

theorem S_mul (C : List α) (a : Nat) (f : α → Nat) :
    S C (fun x => a * f x) = a * S C f := by
  induction C with
  | nil => simp [S]
  | cons x C ih => rw [S_cons, ih, S_cons, Nat.mul_add]

theorem S_le {C : List α} {f g : α → Nat} (p : ∀ x ∈ C, f x ≤ g x) :
    S C f ≤ S C g := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons x C ih =>
    simp only [List.forall_mem_cons] at p
    rw [S_cons, S_cons]
    exact Nat.add_le_add p.1 (ih p.2)

theorem S_eq {C : List α} {f g : α → Nat} (p : ∀ x ∈ C, f x = g x) :
    S C f = S C g :=
  Nat.le_antisymm (S_le fun x hx => Nat.le_of_eq (p x hx))
    (S_le fun x hx => Nat.le_of_eq (p x hx).symm)


theorem S_swap (A : List α) (C : List β) (f : α → β → Nat) :
    S A (fun x => S C (f x)) = S C (fun y => S A (fun x => f x y)) := by
  induction A with
  | nil => simp only [show ∀ g, S [] g = 0 from fun _ => rfl, S_const, Nat.mul_zero]
  | cons x A ih => simp only [S_cons,ih,S_add]


theorem S_part (C : List α) (p : α → Prop) (f : α → Nat) [DecidablePred p] :
    S (part C p) f = S C (fun x => if p x then f x else 0) := by
  induction C with
  | nil => rfl
  | cons x C ih =>
    by_cases h : p x <;> simp [S,part,h] at ih ⊢ <;> exact ih

noncomputable def excess (I : α → β → Prop) (D : List β) (x : α) :=
  (part D (I x)).length - 1

structure Side (k F : Nat) (I : α → β → Prop) (B U : List α) (D W : List β) : Prop where
  nb : B.Nodup
  lb : B.length = k+1
  nu : U.Nodup
  lu : U.length ≤ F
  dis : ∀ x ∈ U, x ∉ B
  cover : ∀ x, ∃ l ∈ D++W, I x l
  crowd : Crowded I (B++U) D
  sec : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ l, I a l → I b l → l ∈ D++W
  zero : ∀ x, x ∉ B++U → excess I D x = 0
  mass : S U (excess I D) ≤ F

end Square.Fault
