import JointPlan
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
namespace Plan
variable (c : Plan z d R)
variable (use : c.Label → Prop) (f : c.Label → c.World)
abbrev gt (l : c.Gates) : c.Label := (.inl l)
abbrev sl (l : Σ i, c.LS i) : c.Label := (.inr (.inl l))
abbrev sm (l : Σ j, c.MS j) : c.Label := (.inr (.inr (.inl l)))
abbrev bg (l : Σ i, (c.big i).Label) : c.Label := (.inr (.inr (.inr (.inl l))))
abbrev mi (l : Σ i, (c.mid i).Label) : c.Label := (.inr (.inr (.inr (.inr (.inl l)))))
abbrev ex (l : c.Extras) : c.Label := (.inr (.inr (.inr (.inr (.inr (.inl l))))))
abbrev cr (l : ↥b.labels) : c.Label := (.inr (.inr (.inr (.inr (.inr (.inr l))))))

def kept {T : Type} [Fintype T] (l : T → c.Label) := univ.filter fun i => use (l i)
def gb := (c.kept use c.gt).image fun i => (f (c.gt i)).gate
def gl (i : Fin m) := c.kept use (fun l : c.LS i => c.sl ⟨i,l⟩)
def gm (j : J) := c.kept use (fun l : c.MS j => c.sm ⟨j,l⟩)
def vl (i : Fin m) (l : c.LS i) := (f (c.sl ⟨i,l⟩)).ls i
def vm (j : J) (l : c.MS j) := (f (c.sm ⟨j,l⟩)).ms j
abbrev hl (i : Fin m) := ↥(slots (c.gl use i) (c.vl f i))
abbrev hm (j : J) := ↥(slots (c.gm use j) (c.vm f j))

theorem slnum (i : Fin m) : Fintype.card (c.LS i) + N i.val = Fintype.card (c.L i) := by
  unfold LS
  rw [Fintype.card_fin,Nat.sub_add_cancel (c.large i)]
theorem smnum (j : J) : Fintype.card (c.MS j) + Fintype.card (Q j) = Fintype.card (c.M j) := by
  unfold MS
  rw [Fintype.card_fin,Nat.sub_add_cancel (c.medium j)]

def largeRows (i : Prime m N) :=
  (c.big i).rows (fun l => use (c.bg ⟨i,l⟩)) (fun l => (f (c.bg ⟨i,l⟩)).lg i)
    (fun l => (f (c.bg ⟨i,l⟩)).val i.1) (Nat.lt_trans Nat.zero_lt_one (c.ap i)) (c.origin.val i.1)

def mediumRows (i : Sigma Q) :=
  (c.mid i).rows (fun l => use (c.mi ⟨i,l⟩)) (fun l => (f (c.mi ⟨i,l⟩)).md i)
    (fun l => (f (c.mi ⟨i,l⟩)).ms i.1) (Nat.lt_trans Nat.zero_lt_one (c.aq i)) (c.origin.ms i.1)

def block (i : Fin m) : SharpSlots.Block (c.hl use f i) (Fin (N i.val)) (c.G i) R where
  D := Option (Fin d)
  V := c.digit i
  W p := c.X ⟨i,p⟩
  a p := c.a ⟨i,p⟩
  rows p := c.largeRows use f ⟨i,p⟩
  pattern s := c.pair i s.1.val s.2
  inject := by
    intro s t h
    exact Prod.ext (Subtype.ext (funext fun j => congrFun h (some j))) (congrFun h none)
  pos := by rw [Fintype.card_fin]; exact z.pos i.val
  slots := by
    rw [Fintype.card_fin]
    exact enough_slots _ _ _ (c.slnum i).le

def system (j : J) : SharpMarginal.System (c.hm use f j) (Q j) (fun q => c.Y ⟨j,q⟩) :=
  SharpTrigger.Data.system (m:=fun q => c.u ⟨j,q⟩) (fun q => c.mediumRows use f ⟨j,q⟩)
    Subtype.val Subtype.val_injective (c.qp j) (enough_slots _ _ _ (c.smnum j).le) (c.enough j)

def dest (l : c.Extras) := (f (c.ex l)).gate
def rest := c.kept use c.ex
def banned (g : Point c.G) (i : Fin m) (p : Fin (N i.val)) :=
  ((c.rest use).filter fun l => c.dest f l = g ∧ c.ep l = ⟨i,p⟩).image
    fun l => (f (c.ex l)).lg ⟨i,p⟩
def alive := b.labels.filter fun l => ∃ h, use (c.cr ⟨l,h⟩)
def assign (l : ℕ) := if h : l ∈ b.labels then f (c.cr ⟨l,h⟩) else c.origin

#print axioms block
#print axioms system
end Plan
end E1189.Joint
