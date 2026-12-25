import SharpMarginal
import SharpGate
import SharpSelectors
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

/-- Data fixed once for all reassignments. Each label uses one prime in each
medium group in md, and the large primes in lg. Rows can be empty. -/
structure Book (I : Type) (Q : J → Type) where
  labels : Finset ℕ
  lg : ℕ → Finset I
  md : ℕ → Finset J
  pick : ℕ → ∀ j, Q j
  position : ℕ → ℕ
  groups : Finset I → ℕ → Finset J

namespace Book
variable (b : Book I Q)

def coord (l : ℕ) (j : J) : Sigma Q := ⟨j,b.pick l j⟩
def medium (l : ℕ) := (b.md l).image (b.coord l)
def supports := b.labels.image b.lg
def atRow (P : Finset I) := b.labels.filter (fun l => b.lg l = P)

theorem coord_inj (l : ℕ) : Function.Injective (b.coord l) :=
  fun _ _ e => congrArg Sigma.fst e

theorem unpack {l t : ℕ} (eq : b.medium l = b.medium t) :
    ∀ j ∈ b.md l, b.pick l j = b.pick t j := by
  intro j hj
  have mem : b.coord l j ∈ b.medium t := eq ▸ mem_image_of_mem _ hj
  obtain ⟨i,_,e⟩ := mem_image.mp mem
  have hij : i = j := congrArg Sigma.fst e
  subst i
  exact eq_of_heq (Sigma.mk.inj e).2.symm

structure Layout (D A R x : ℕ) : Prop where
  rp : 0 < R
  nonempty : ∀ l ∈ b.labels, (b.lg l).Nonempty
  degree : ∀ l ∈ b.labels, (b.lg l).card ≤ D
  arity : ∀ l ∈ b.labels, (b.md l).card ≤ A
  within : ∀ l ∈ b.labels, b.position l < R^((b.lg l).card-1)
  mapped : ∀ l ∈ b.labels, b.md l = b.groups (b.lg l) (b.position l)
  unique : ∀ l ∈ b.labels, ∀ t ∈ b.labels, b.lg l = b.lg t →
    b.position l = b.position t → (∀ j ∈ b.md l, b.pick l j = b.pick t j) → l = t
  height : ∀ P : Finset I, ∀ i < R^(P.card-1), ∏ j ∈ b.groups P i, Fintype.card (Q j) ≤ x

namespace Layout
variable {b : Book I Q} (h : b.Layout D A R x)
include h

theorem mult (P : Finset I) : Multiplicity (b.atRow P) b.medium (R^D) := by
  intro H
  let L := (b.atRow P).filter fun l => b.medium l = H
  have info (l) (hl : l ∈ L) := And.intro (mem_filter.mp (mem_filter.mp hl).1)
    (mem_filter.mp hl).2
  apply card_le_card_of_injOn b.position (t:=range (R^D)) ?_ ?_ |>.trans (card_range _).le
  · intro l hl
    have m := (info l hl).1.1
    exact mem_range.mpr ((h.within l m).trans_le (Nat.pow_le_pow_right h.rp
      ((Nat.sub_le _ _).trans (h.degree l m))))
  · intro l hl t ht eq
    obtain ⟨⟨m,e⟩,a⟩ := info l hl
    obtain ⟨⟨n,f⟩,c⟩ := info t ht
    exact h.unique l m t n (e.trans f.symm) eq (b.unpack (a.trans c.symm))

theorem copies (P : Finset I) (i : ℕ) :
    ((b.atRow P).filter (fun l => b.position l = i)).card ≤
      ∏ j ∈ b.groups P i, Fintype.card (Q j) := by
  let L := (b.atRow P).filter (fun l => b.position l = i)
  have info (l) (hl : l ∈ L) := And.intro (mem_filter.mp (mem_filter.mp hl).1)
    (mem_filter.mp hl).2
  let f : ↥L → (∀ j : ↥(b.groups P i), Q j.val) := fun l j => b.pick l.val j.val
  have inj : Function.Injective f := by
    intro l t eq
    obtain ⟨⟨m,e⟩,a⟩ := info _ l.property
    obtain ⟨⟨n,u⟩,c⟩ := info _ t.property
    apply Subtype.ext
    apply h.unique l m t n (e.trans u.symm) (a.trans c.symm)
    intro j hj
    rw [h.mapped l m,e,a] at hj
    exact congrFun eq ⟨j,hj⟩
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_pi] at le
  exact le.trans (prod_attach (b.groups P i) (fun j => Fintype.card (Q j))).le
end Layout
end Book
end E1189.Joint
