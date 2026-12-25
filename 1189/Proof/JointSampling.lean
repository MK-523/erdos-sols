import JointBook
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}
namespace Book
variable (b : Book I Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
variable {F : Finset (Finset ℕ)} {T : Finset ℕ}

def raw (P : Finset I) : Test (Sigma Q) ℕ W where
  labels := b.atRow P
  supp := b.medium
  mark l z v := if v = f l z then 1 else 0
  nn := by intros; split <;> norm_num
  le_one := by intros; split <;> norm_num

def grouped (P : Finset I) : Test J ℕ (fun j => (a j).Space) where
  labels := b.atRow P
  supp := b.md
  mark l j y := if y.2 (b.pick l j) = f l (b.coord l j) then 1 else 0
  nn := by intros; split <;> norm_num
  le_one := by intros; split <;> norm_num

structure Parameters (D A R x U r : ℕ) : Prop extends b.Layout D A R x where
  xpos : 2 ≤ x
  upos : 0 < U
  count : b.supports.card ≤ x
  order : x^6 ≤ U^r
  load : (↑(R^D:ℕ):ℚ) * (1 + (r * A : ℕ) + (Fintype.card J:ℚ)*(5/4))^A ≤ U

variable {b}
def num (R : ℕ) (P : Finset I) := R^(P.card-1)

def batches (h : b.Layout D A R x) (P : Finset I) :
    (b.grouped a f P).Pack (fun j => Fintype.card (Q j)) (num R P) x := by
  have pos : 0 < num R P := Nat.pow_pos h.rp
  let index (l : ℕ) : Fin (num R P) := ⟨b.position l % num R P, Nat.mod_lt _ pos⟩
  have eq (l : ℕ) (m : l ∈ b.atRow P) : (index l).val = b.position l := by
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact Nat.mod_eq_of_lt (by unfold num; rw [← v]; exact h.within l u)
  refine ⟨index,fun i => b.groups P i.val,fun j => (a j).pos,?_,?_,?_⟩
  · intro l m
    obtain ⟨u,v⟩ := mem_filter.mp (show l ∈ b.atRow P from m)
    change b.md l = b.groups P (index l).val
    rw [eq l m,h.mapped l u,v]
  · intro i
    apply le_trans _ (h.copies P i.val)
    apply card_le_card
    intro l m
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u, (eq l u).symm.trans (congrArg Fin.val v)⟩
  · exact fun i => Nat.cast_le.mpr (h.height P i.val i.isLt)

def experiment (h : b.Parameters D A R x U r) (F : Finset (Finset ℕ)) (sel : ℕ → I)
    (inj : ∀ t ∈ F, Set.InjOn sel ↑t) :
    Experiment a ↥b.supports ℕ F R x where
  rows P := b.raw f P.val
  U := U
  D := A
  N := R^D
  r := r
  pos := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.xpos)
  upos := Nat.cast_pos.mpr h.upos
  count := by rw [Fintype.card_coe]; exact Nat.cast_le.mpr h.count
  large := by exact_mod_cast h.order
  mult P := h.toLayout.mult P.val
  arity P l hl := card_image_le.trans (h.arity l (mem_filter.mp
    (show l ∈ b.atRow P.val from hl)).1)
  points _ l _ z _ := ⟨f l z,fun _ ne => if_neg ne⟩
  budget := h.load
  tests t := b.grouped a f (t.image sel)
  live _ := live
  pack t ht := by
    have pk := batches a f h.toLayout (t.image sel)
    unfold num at pk
    rw [card_image_of_injOn (inj t ht)] at pk
    exact pk
  marks _ _ l _ j _ := ⟨b.pick l j,f l (b.coord l j),fun _ ne => if_neg ne⟩
end Book
end E1189.Joint
