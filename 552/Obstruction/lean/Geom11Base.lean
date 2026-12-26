import FaultWeights
import Sizes
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

noncomputable def wt (I : α → β → Prop) (B : List α) (y : β) :=
  (part B (fun x => I x y)).length

abbrev rev (I : α → β → Prop) := fun y x => I x y

theorem wt_eq (I : α → β → Prop) (B : List α) (y : β) :
    wt I B y = S B (fun x => if I x y then 1 else 0) := by
  simpa only [wt,S_const,Nat.mul_one] using S_part B (fun x => I x y) (fun _ => 1)

theorem swapWeight (I : α → β → Prop) (B : List α) (D : List β) :
    S D (wt I B) = S B (wt (rev I) D) := by
  rw [show wt I B = _ from funext (wt_eq I B), show wt (rev I) D = _ from funext (wt_eq (rev I) D)]
  exact S_swap D B (fun y x => if I x y then 1 else 0)

theorem sAppend (X Y : List α) (f : α → Nat) : S (X++Y) f = S X f + S Y f := by
  simp [S]

theorem restrict (nA : A.Nodup) (nB : B.Nodup) (sub : A ⊆ B) (f : α → Nat) :
    S A f = S B (fun x => if x ∈ A then f x else 0) := by
  have perm : A.Perm (part B (fun x => x ∈ A)) :=
    (List.perm_ext_iff_of_nodup nA (ndPart nB _)).mpr
      (fun x => by rw [memPart]; exact ⟨fun h => ⟨sub h,h⟩,And.right⟩)
  rw [← S_part B (fun x => x ∈ A) f]
  exact (perm.map f).sum_nat

theorem sMono (nA : A.Nodup) (nB : B.Nodup) (sub : A ⊆ B) (f : α → Nat) :
    S A f ≤ S B f := by
  rw [restrict nA nB sub f]
  exact S_le fun _ _ => by split <;> omega

theorem partWeight (I : α → β → Prop) (f : α → Nat) (A : List α) (C : List β) :
    S C (fun y => S (part A (fun x => I x y)) f) =
      S A (fun x => wt (rev I) C x * f x) := by
  simp only [S_part]
  rw [S_swap]
  refine S_eq fun x _ => ?_
  have e := S_part C (I x) (fun _ => f x)
  rw [S_const] at e
  exact e.symm

theorem wt_le (p : Plane q I) (nB : B.Nodup) (y : β) :
    wt I B y ≤ q+1 := by
  obtain ⟨L,_,sz,mem⟩ := p.cols y
  rw [← sz]
  exact (ndPart nB _).length_le_of_subset
    (show part B (fun x => I x y) ⊆ L from fun {_} h => (mem _).mpr (memPart.mp h).2)

theorem wt_all (p : Plane q I) (nA : A.Nodup) (all : ∀ x, x ∈ A) (y : β) :
    wt I A y = q+1 := by
  exact Size.unique (A:=fun x => I x y)
    ⟨_,ndPart nA _,rfl,fun x => by simp [all]⟩ (p.cols y)

theorem wt_add (I : α → β → Prop) (B X : List α) (y : β) :
    wt I (B++X) y = wt I B y + wt I X y := by
  simp only [wt_eq,sAppend]

theorem wt_one (p : Plane q I) (nA : A.Nodup) (all : ∀ x, x ∈ A)
    {y z : β} (ne : y ≠ z) :
    wt I (part A (fun x => I x y)) z = 1 := by
  obtain ⟨x,xy,xz⟩ := p.meet _ _ ne
  have perm : (part (part A (fun v => I v y)) (fun v => I v z)).Perm [x] := by
    refine (List.perm_ext_iff_of_nodup (ndPart (ndPart nA _) _) (by simp)).mpr ?_
    intro v
    simp only [memPart,all,true_and,List.mem_singleton]
    exact ⟨fun h => p.dual.rect ne h.1 xy h.2 xz, fun e => e.symm ▸ ⟨xy,xz⟩⟩
  exact perm.length_eq

theorem project (p : Plane q I) (nA : A.Nodup) (all : ∀ x, x ∈ A)
    (nD : D.Nodup) (y : β) :
    S (part A (fun x => I x y)) (wt (rev I) D) =
      D.length + (if y ∈ D then q else 0) := by
  rw [← swapWeight]
  have e : S D (wt I (part A (fun x => I x y))) =
      S D (fun z => 1 + if z ∈ [y] then q else 0) := by
    refine S_eq fun z _ => ?_
    by_cases yz : y = z
    · subst z
      rw [if_pos (by simp)]
      have a : part (part A (fun x => I x y)) (fun x => I x y) = part A (fun x => I x y) := by
        simp [part]
      unfold wt
      rw [a]
      exact (wt_all p nA all y).trans (Nat.add_comm _ _)
    · rw [wt_one p nA all yz,if_neg (by simp [Ne.symm yz]),Nat.add_zero]
  rw [e,S_add,S_const,Nat.mul_one]
  by_cases hy : y ∈ D
  · rw [if_pos hy,← restrict (by simp : [y].Nodup) nD (by simpa) (fun _ => q),
      S_const,List.length_singleton,Nat.one_mul]
  · have z : S D (fun z => if z ∈ [y] then q else 0) = S D (fun _ => 0) :=
      S_eq fun z hz => if_neg (fun t => hy ((show z=y from List.mem_singleton.mp t) ▸ hz))
    rw [z,S_const,Nat.mul_zero,if_neg hy]

end Square.Geom
