import DenseConcreteAll
import DenseConcreteTags

/-! # The finite book of positions and medium choices -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2500000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}

abbrev Cell (m : Partition s b x) (n : Row m → ℕ) := Σ P : Big s b, Tag P m n
def mask (u : Cell m n) := Active u.1 m n u.2
abbrev Word (u : Cell m n) := ∀ j : ↥(mask u), Q m j.val
abbrev Label (m : Partition s b x) (n : Row m → ℕ) := Σ u : Cell m n, Word u

def defaultPick (m : Partition s b x) (j : J m) : Q m j :=
  ⟨(m.inhabited j.val j.property).choose,(m.inhabited j.val j.property).choose_spec⟩

def selectWord (l : Label m n) (j : J m) : Q m j :=
  if h : j ∈ mask l.1 then l.2 ⟨j,h⟩ else defaultPick m j

def code (l : Label m n) := (Fintype.equivFin (Label m n) l).val
theorem code_inj : Function.Injective (code (m:=m) (n:=n)) :=
  fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)

namespace Data
variable (a : Data m E P₀ n)

def route (u : Cell m n) : Finset (I s b) × ℕ :=
  (lift s b u.1.val,(a.slot u.1 u.2).val)

theorem route_inj : Function.Injective a.route := by
  rintro ⟨P,e⟩ ⟨P',e'⟩ eq
  have same : lift s b P.val = lift s b P'.val := congrArg Prod.fst eq
  have key : P = P' := Subtype.ext ((lift_image P.property).symm.trans
    ((congrArg (Finset.image (p s b)) same).trans (lift_image P'.property)))
  subst P'
  have pair : e = e' := (a.slot P).injective (Fin.ext (congrArg Prod.snd eq))
  rw [pair]

def book : Book (I s b) (Q m) where
  labels := univ.image (code (m:=m) (n:=n))
  lg := Function.extend code (fun l : Label m n => (a.route l.1).1) (fun _ => ∅)
  md := Function.extend code (fun l : Label m n => mask l.1) (fun _ => ∅)
  pick := Function.extend code (selectWord (m:=m) (n:=n)) (fun _ => defaultPick m)
  position := Function.extend code (fun l : Label m n => (a.route l.1).2) (fun _ => 0)
  groups P i := Function.extend a.route mask (fun _ => ∅) (P,i)

theorem labels {l : ℕ} :
    l ∈ a.book.labels ↔ ∃ w : Label m n, code w = l := by simp [book]

theorem named (w : Label m n) : code w ∈ a.book.labels := (a.labels).mpr ⟨w,rfl⟩

@[simp] theorem lg (w : Label m n) :
    a.book.lg (code w) = lift s b w.1.1.val :=
  by simp only [book,code_inj.extend_apply,route]

@[simp] theorem md (w : Label m n) :
    a.book.md (code w) = mask w.1 :=
  by simp only [book,code_inj.extend_apply,route]

@[simp] theorem pos (w : Label m n) :
    a.book.position (code w) = (a.slot w.1.1 w.1.2).val :=
  by simp only [book,code_inj.extend_apply,route]

@[simp] theorem picks (w : Label m n) : a.book.pick (code w) = selectWord w :=
  by simp only [book,code_inj.extend_apply,route]

theorem groups (u : Cell m n) :
    a.book.groups (a.route u).1 (a.route u).2 = mask u :=
  by simp only [book,Prod.mk.eta,a.route_inj.extend_apply]

theorem write (u : Cell m n) (v : ∀ j, Q m j) :
    ∃ l ∈ a.book.labels, a.book.lg l = lift s b u.1.val ∧
      a.book.position l = (a.slot u.1 u.2).val ∧ a.book.md l = mask u ∧
      ∀ j ∈ a.book.md l, a.book.pick l j = v j := by
  let w : Label m n := ⟨u,fun j => v j.val⟩
  refine ⟨code w,a.named w,a.lg w,a.pos w,a.md w,?_⟩
  rw [a.md,a.picks]
  intro j hj
  rw [selectWord,dif_pos hj]

#print axioms write
end Data
end E1189.Dense.Concrete
