import Gates
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# Product assignments for the grouped-prime construction

We parameterize every row by its own set of labels. No covering
predicate or residue assignment occurs in the numerical hypotheses.
An individual label imposes equalities only on the coordinates of
its row. A selector trigger tests exactly one coordinate. Its choice
does not affect coverage, so the theorem permits any load balancing.
-/
noncomputable section
namespace E1189.Construct
open Finset
open scoped Classical

variable {I P Q : Type} [Fintype P] [Fintype Q] [DecidableEq I]

structure Data (I P Q : Type) where
  group : P → I
  g : I → ℕ
  s : I → Fin 20 → ℕ
  p : P → ℕ
  q : Q → ℕ
  h : P → ℕ
  R : P → ℕ
  r : Q → ℕ
  t : P → Q → ℕ
  axis : ∀ a, Fin (h a) → Option (Fin 20)
  gatePos : ∀ i, 0 < g i

namespace Data
variable (d : Data I P Q)

abbrev Group (i : I) := {a : P // d.group a = i}
def H (i : I) := ∏ j, d.s i j
def J (i : I) := Fintype.card (d.Group i)
def A (a : P) := ∑ b, d.t a b
def singles (a : P) := d.p a - d.h a - d.A a - d.R a

structure Fits : Prop where
  selector : ∀ i, d.J i ≤ d.H i
  medium : ∀ b, d.r b ≤ d.q b
  large : ∀ a, d.h a + d.A a + d.R a ≤ d.p a

abbrev Gate := (i : I) → Fin (d.g i)
abbrev Sel (i : I) := (j : Fin 20) → Fin (d.s i j)
def zero : d.Gate := fun i => ⟨0,d.gatePos i⟩

structure Point where
  gate : d.Gate
  sel : ∀ i, d.Sel i
  med : ∀ b, Fin (d.q b)
  big : ∀ a, Fin (d.p a)

abbrev SelectorParts (i : I) := Fin (d.H i - d.J i) ⊕ d.Group i
abbrev MediumParts (b : Q) := Fin (d.q b - d.r b) ⊕ Fin (d.r b)
abbrev LargeParts (a : P) :=
  Fin (d.singles a) ⊕ Fin (d.h a) ⊕ (Σ b, Fin (d.t a b)) ⊕ Fin (d.R a)

variable {d} (ok : d.Fits)
include ok in
theorem sel_size (i : I) : Fintype.card (d.Sel i) = Fintype.card (d.SelectorParts i) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Nat.sub_add_cancel (ok.selector i)).symm

include ok in
theorem med_size (b : Q) : Fintype.card (Fin (d.q b)) = Fintype.card (d.MediumParts b) := by
  simp only [MediumParts,Fintype.card_sum,Fintype.card_fin]
  exact (Nat.sub_add_cancel (ok.medium b)).symm

include ok in
theorem big_size (a : P) : Fintype.card (Fin (d.p a)) = Fintype.card (d.LargeParts a) := by
  simp only [LargeParts,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  unfold singles
  have he : (∑ b, d.t a b) = d.A a := rfl
  rw [he]
  have := ok.large a
  omega

namespace Fits

def sel (i : I) : d.Sel i ≃ d.SelectorParts i := Fintype.equivOfCardEq (sel_size ok i)
def med (b : Q) : Fin (d.q b) ≃ d.MediumParts b := Fintype.equivOfCardEq (med_size ok b)
def big (a : P) : Fin (d.p a) ≃ d.LargeParts a := Fintype.equivOfCardEq (big_size ok a)

def design (a : P) : d.Sel (d.group a) :=
  (ok.sel (d.group a)).symm (.inr ⟨a,rfl⟩)

end Fits

variable (d)
abbrev GRow := {w : d.Gate // ¬ Gates.two (fun i y => y = d.zero i) w}
abbrev HRow := Σ i, Fin (d.H i - d.J i)
abbrev QRow := Σ b, Fin (d.q b - d.r b)
abbrev PRow := Σ a, Fin (d.singles a)
abbrev SRow := Σ a, Fin (d.h a)
abbrev MRow := Σ a, Σ b, Fin (d.t a b) × Fin (d.r b)
variable [LinearOrder P]
abbrev Pair := {u : P × P // u.1 < u.2 ∧ d.group u.1 ≠ d.group u.2}
abbrev XRow := Σ u : d.Pair, Fin (d.R u.val.1) × Fin (d.R u.val.2)
abbrev Label := d.GRow ⊕ d.HRow ⊕ d.QRow ⊕ d.PRow ⊕ d.SRow ⊕ d.MRow ⊕ d.XRow

def gates (z : d.GRow) : d.Label := .inl z
def selectors (z : d.HRow) : d.Label := .inr (.inl z)
def medium (z : d.QRow) : d.Label := .inr (.inr (.inl z))
def single (z : d.PRow) : d.Label := .inr (.inr (.inr (.inl z)))
def trigger (z : d.SRow) : d.Label := .inr (.inr (.inr (.inr (.inl z))))
def mixed (z : d.MRow) : d.Label := .inr (.inr (.inr (.inr (.inr (.inl z)))))
def cross (z : d.XRow) : d.Label := .inr (.inr (.inr (.inr (.inr (.inr z)))))

namespace Fits
variable {d}
def Triggered (a : P) (s : Option (Fin 20)) (x : d.Point) : Prop :=
  match s with
  | none => x.gate (d.group a) = d.zero (d.group a)
  | some j => x.sel (d.group a) j = ok.design a j

def Hit (l : d.Label) (x : d.Point) : Prop :=
  match l with
  | .inl w => x.gate = w.val
  | .inr (.inl ⟨i,u⟩) => ok.sel i (x.sel i) = .inl u
  | .inr (.inr (.inl ⟨b,u⟩)) => ok.med b (x.med b) = .inl u
  | .inr (.inr (.inr (.inl ⟨a,u⟩))) => ok.big a (x.big a) = .inl u
  | .inr (.inr (.inr (.inr (.inl ⟨a,u⟩)))) =>
    ok.big a (x.big a) = .inr (.inl u) ∧ ok.Triggered a (d.axis a u) x
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,u,v⟩))))) =>
    ok.big a (x.big a) = .inr (.inr (.inl ⟨b,u⟩)) ∧ ok.med b (x.med b) = .inr v
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨(a,c),_⟩,u,v⟩))))) =>
    ok.big a (x.big a) = .inr (.inr (.inr u)) ∧
    ok.big c (x.big c) = .inr (.inr (.inr v))

variable {x : d.Point}

theorem distinguish (miss : ¬ ∃ l : d.Label, ok.Hit l x) (i : I)
    (active : x.gate i = d.zero i) :
    ∃ a : P, d.group a = i ∧ ∃ u, ok.big a (x.big a) = .inr (.inr (.inr u)) := by
  cases hs : ok.sel i (x.sel i) with
  | inl r => exact (miss ⟨d.selectors ⟨i,r⟩,hs⟩).elim
  | inr a =>
    obtain ⟨a,ha⟩ := a
    subst i
    have hx : x.sel (d.group a) = ok.design a :=
      (ok.sel (d.group a)).eq_symm_apply.mpr hs
    cases hp : ok.big a (x.big a) with
    | inl r => exact (miss ⟨d.single ⟨a,r⟩,hp⟩).elim
    | inr z =>
      cases z with
      | inl u =>
        have trig : ok.Triggered a (d.axis a u) x := by
          cases d.axis a u with
          | none => exact active
          | some j => exact congrFun hx j
        exact (miss ⟨d.trigger ⟨a,u⟩,hp,trig⟩).elim
      | inr z =>
        cases z with
        | inl z =>
          obtain ⟨b,u⟩ := z
          cases hm : ok.med b (x.med b) with
          | inl r => exact (miss ⟨d.medium ⟨b,r⟩,hm⟩).elim
          | inr v => exact (miss ⟨d.mixed ⟨a,b,u,v⟩,hp,hm⟩).elim
        | inr u => exact ⟨a,rfl,u,hp⟩

/-- With the base residue zero, every point is covered by an actual
label, irrespective of the choice of trigger coordinates. -/
theorem covers (x : d.Point) : ∃ l : d.Label, ok.Hit l x := by
  by_contra miss
  have act : Gates.two (fun i y => y = d.zero i) x.gate := by
    by_contra h
    exact miss ⟨d.gates ⟨x.gate,h⟩,rfl⟩
  obtain ⟨i,j,hij,hi,hj⟩ := act
  obtain ⟨a,ha,u,hu⟩ := ok.distinguish miss i hi
  obtain ⟨c,hc,v,hv⟩ := ok.distinguish miss j hj
  have ne : d.group a ≠ d.group c := by rwa [ha,hc]
  rcases lt_or_gt_of_ne (show a ≠ c from fun h => ne (congrArg d.group h)) with lt|gt
  · exact miss ⟨d.cross ⟨⟨(a,c),lt,ne⟩,u,v⟩,hu,hv⟩
  · exact miss ⟨d.cross ⟨⟨(c,a),gt,ne.symm⟩,v,u⟩,hv,hu⟩

#print axioms covers
end Fits
end Data
end E1189.Construct

