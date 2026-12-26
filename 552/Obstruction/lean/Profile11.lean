import Quota11
import Iso11

namespace E552.Reserve
open E552.Defect E552.Network E552.Reg E552.Unrestricted

variable {k c b B t : Nat} {G H : Rows}

/-- The original parallel classes persist after taking the factor.
The number of lines per class still equals the original degree. -/
def Profile (k c B b t : Nat) (H : Rows) : Prop :=
  Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → (H x).length=k-c) ∧
  (∀ x, x<k^2 → c-b ≤ ((fewWalks (k^2) 0 H x).filter fun y => decide (y≠x)).length) ∧
  (∀ x, x<k^2 → (fewWalks (k^2) t H x).length ≤ c+b+1) ∧
  ∃ (C : List Nat) (F W : Rows),
      C.Nodup ∧ C.length=2*(b-B) ∧ (∀ a ∈ C, (F a).length=k-b) ∧
      Frame.ValidLines (k^2) (k-b) H (C.flatMap F) W ∧
      (∀ a ∈ C, ∀ i ∈ F a, ∀ j ∈ F a, i≠j → ∀ x ∈ W i, x ∉ W j) ∧
      (Frame.exceptional (k^2) C F W).length ≤ 4*b^2*k ∧
      209*(Frame.exceptional (k^2) C F W).length ≤ 2*k^2 ∧
      ∀ x, x<k^2 → x ∉ Frame.exceptional (k^2) C F W →
        (fewWalks (k^2) t H x).length ≤ c-b+(2*B+1)

def Tuned (k c B b t : Nat) := ∃ H, Profile k c B b t H


theorem high (h : Profile k c B b t G) {x : Nat} (xb : x<k^2) :
    c-b ≤ (fewWalks (k^2) 0 G x).length :=
  Nat.le_trans (h.2.2.2.1 x xb) (List.length_filter_le _ _)

theorem low (h : Profile k c B b t G) (kp : 0<k) :
    ∃ x, x<k^2 ∧ (fewWalks (k^2) 0 G x).length ≤ c-b+(2*B+1) := by
  obtain ⟨_,_,_,_,_,C,F,W,_,_,_,_,_,_,err,cap⟩ := h
  have pos : 0<k^2 := Nat.pow_pos kp
  have someX : ∃ x, x<k^2 ∧ x ∉ Frame.exceptional (k^2) C F W := by
    apply Classical.byContradiction
    intro no
    have sub : List.range (k^2) ⊆ Frame.exceptional (k^2) C F W := by
      intro x hx
      exact Classical.byContradiction fun miss => no ⟨x,List.mem_range.mp hx,miss⟩
    have le := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at le
    omega
  obtain ⟨x,xb,ok⟩ := someX
  refine ⟨x,xb,Nat.le_trans (List.Nodup.length_le_of_subset
    (List.filter_sublist.nodup List.nodup_range) ?_) (cap x xb ok)⟩
  intro y hy
  obtain ⟨yb,w⟩ := mem_fewWalks.mp hy
  exact mem_fewWalks.mpr ⟨yb,by omega⟩

theorem separate {a : Nat} (h : Profile k c B a t G) (e : Profile k c B b t H)
    (kp : 0<k) (gap : a+(2*B+1)<b) (bc : b≤c) (f : Nat → Nat) :
    ¬ Iso (k^2) G H f := by
  intro iso
  obtain ⟨y,yb,small⟩ := low e kp
  obtain ⟨x,xb,rfl⟩ := iso.2.2.1 y yb
  have large := high h xb
  rw [iso_score h.1 e.1 iso xb] at large
  omega

#print axioms separate
end E552.Reserve
