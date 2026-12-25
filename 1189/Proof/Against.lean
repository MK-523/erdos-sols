import ConstructGrid
import ForceBase
import Random
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

structure Against (d : Data I P Q) where
  on : d.Label → Prop
  target : d.Label → d.Grid

namespace Against
variable (a : d.Against)

def Covers := ∀ x : d.Grid, ∃ l, a.on l ∧ ∀ j ∈ d.supp l, x j = a.target l j

def missed : Finset d.Gate := univ \ ((univ.filter fun u => a.on (d.gates u)).image
  fun u => (d.point (a.target (d.gates u))).gate)

abbrev Vector := Fin 20 → ℕ
def unpack {i : I} (y : d.Sel i) : Vector := fun j => (y j).val
def selFree (i : I) : Finset (d.Sel i) :=
  univ \ ((univ.filter fun u => a.on (d.selectors ⟨i,u⟩)).image
  fun u => (d.point (a.target (d.selectors ⟨i,u⟩))).sel i)
def sel (i : I) : Finset Vector := (a.selFree i).image (unpack (d:=d) (i:=i))

def qFree (b : Q) : Finset (Fin (d.q b)) :=
  univ \ ((univ.filter fun u => a.on (d.medium ⟨b,u⟩)).image
  fun u => a.target (d.medium ⟨b,u⟩) (d.medIx b))
abbrev W (b : Q) := ↥(a.qFree b)
abbrev Outcome := ∀ b, a.W b

def mixedOn (p : P) (b : Q) : Finset (Fin (d.t p b) × Fin (d.r b)) :=
  univ.filter fun u => a.on (d.mixed ⟨p,b,u⟩)
def mixedAt (p : P) (b : Q) (y : a.W b) :=
  (a.mixedOn p b).filter fun u => a.target (d.mixed ⟨p,b,u⟩) (d.medIx b) = y.val
def hit (p : P) (b : Q) (y : a.W b) := (a.mixedAt p b y).card
def pairs (p : P) (b : Q) := (a.mixedOn p b).card

def singlesOn (p : P) := univ.filter fun u => a.on (d.single ⟨p,u⟩)
def trigOn (p : P) := univ.filter fun u => a.on (d.trigger ⟨p,u⟩)
def missing (p : P) := d.singles p - (a.singlesOn p).card + (d.h p - (a.trigOn p).card)
def matchTrig (p : P) (u : Fin (d.h p)) (s : Option (Fin 20) → ℕ) : Prop :=
  (a.target (d.trigger ⟨p,u⟩) (d.trigIx p (d.axis p u))).val = s (d.axis p u)
def localVal {i : I} (g : Fin (d.g i)) (v : Vector) : Option (Fin 20) → ℕ
  | none => g.val
  | some j => v j
def matching (p : P) (s : Option (Fin 20) → ℕ) := (a.trigOn p).filter fun u => a.matchTrig p u s
def eligible (i : I) (p : P) (g : Fin (d.g i)) (v : Vector) :=
  98 * d.h p < 100 * (a.matching p (localVal (d:=d) (i:=i) g v)).card

def cutSingle (p : P) : Finset ℕ :=
  (a.singlesOn p).image fun u => (a.target (d.single ⟨p,u⟩) (d.bigIx p)).val
def cutTrig (p : P) (s : Option (Fin 20) → ℕ) : Finset ℕ :=
  (a.matching p s).image fun u => (a.target (d.trigger ⟨p,u⟩) (d.bigIx p)).val
def cutMixed (p : P) (o : a.Outcome) : Finset ℕ :=
  univ.biUnion fun b => (a.mixedAt p b (o b)).image fun u => (a.target (d.mixed ⟨p,b,u⟩) (d.bigIx p)).val
def dom (w : d.Gate) (s : I → Vector) (o : a.Outcome) (p : P) : Finset ℕ :=
  range (d.p p) \ (a.cutSingle p ∪ a.cutTrig p (localVal (d:=d) (i:=d.group p)
    (w (d.group p)) (s (d.group p))) ∪ a.cutMixed p o)

end Against
end E1189.Construct.Data
