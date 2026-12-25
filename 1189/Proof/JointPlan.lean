import JointReel
import SharpAttach
noncomputable section
namespace E1189.Joint
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}

structure Plan (z : b.Frame N D) (d R : ℕ) where
  g : Fin m → ℕ
  h : Fin m → Fin d → ℕ
  k : J → Fin d → ℕ
  p : Prime m N → ℕ
  q : Sigma Q → ℕ
  ag : ∀ i, 2 ≤ g i
  ah : ∀ i j, 1 < h i j
  ak : ∀ i j, 1 < k i j
  ap : ∀ i, 1 < p i
  aq : ∀ i, 1 < q i
  large : ∀ i : Fin m, N i.val ≤ Fintype.card (∀ t, Fin (h i t))
  medium : ∀ j, Fintype.card (Q j) ≤ Fintype.card (∀ t, Fin (k j t))
  qp : ∀ j, 0 < Fintype.card (Q j)
  a : Prime m N → ℕ
  u : Sigma Q → ℕ
  big : ∀ i, Reel (Option (Fin d)) (p i) R (a i)
  mid : ∀ i, Reel (Fin d) (q i) 1 (u i)
  enough : ∀ j t, 12*Fintype.card (Q j) ≤ u ⟨j,t⟩
  full : z.G = range m
  std : ∀ s j (hj : j < m), z.sel s j = ⟨⟨j,hj⟩,s j⟩
  part : ∀ j q, ∃ l ∈ b.labels, j ∈ b.md l ∧ b.pick l j = q

namespace Plan
variable (c : Plan z d R)

abbrev G (i : Fin m) := Fin (c.g i)
abbrev L (i : Fin m) := ∀ t, Fin (c.h i t)
abbrev M (j : J) := ∀ t, Fin (c.k j t)
abbrev Y (i : Sigma Q) := Fin (c.q i)
abbrev X (i : Prime m N) := Fin (c.p i)
def zero : Point c.G := fun i => ⟨0,by have := c.ag i; omega⟩
def digit (i : Fin m) : Option (Fin d) → Type
  | none => c.G i
  | some t => Fin (c.h i t)
def pair (i : Fin m) (w : c.L i) (v : c.G i) : ∀ t, c.digit i t
  | none => v
  | some t => w t
abbrev Gates := Fin (∏ i, (c.g i - 1))
abbrev LS (i : Fin m) := Fin (Fintype.card (c.L i) - N i.val)
abbrev MS (j : J) := Fin (Fintype.card (c.M j) - Fintype.card (Q j))
abbrev Extras := Stock N c.zero z.sets R
abbrev Label := c.Gates ⊕ (Σ i, c.LS i) ⊕ (Σ j, c.MS j) ⊕ (Σ i, (c.big i).Label) ⊕
  (Σ i, (c.mid i).Label) ⊕ c.Extras ⊕ ↥b.labels

def ep (l : c.Extras) : Prime m N :=
  let i := pivot c.zero l.1
  ⟨⟨i,mem_range.mp (sub_active c.zero l.1.val (max'_mem _ _))⟩,l.2.1⟩

structure World where
  gate : Point c.G
  ls : ∀ i, c.L i
  ms : ∀ j, c.M j
  lg : ∀ i, c.X i
  md : ∀ i, c.Y i

def origin : c.World where
  gate := c.zero
  ls i t := ⟨0,by have := c.ah i t; omega⟩
  ms j t := ⟨0,by have := c.ak j t; omega⟩
  lg i := ⟨0,by have := c.ap i; omega⟩
  md i := ⟨0,by have := c.aq i; omega⟩

def World.val {c : Plan z d R} (w : c.World) (i : Fin m) := c.pair i (w.ls i) (w.gate i)

def Hit (w v : c.World) : c.Label → Prop
  | .inl _ => w.gate = v.gate
  | .inr (.inl l) => w.ls l.1 = v.ls l.1
  | .inr (.inr (.inl l)) => w.ms l.1 = v.ms l.1
  | .inr (.inr (.inr (.inl l))) => w.lg l.1 = v.lg l.1 ∧
    ∀ t ∈ (c.big l.1).limit l.2, w.val l.1.1 t = v.val l.1.1 t
  | .inr (.inr (.inr (.inr (.inl l)))) => w.md l.1 = v.md l.1 ∧
    ∀ t ∈ (c.mid l.1).limit l.2, w.ms l.1.1 t = v.ms l.1.1 t
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) =>
    w.gate = v.gate ∧ w.lg (c.ep l) = v.lg (c.ep l)
  | .inr (.inr (.inr (.inr (.inr (.inr l))))) =>
    (∀ i ∈ b.lg l.val, w.lg i = v.lg i) ∧ (∀ j ∈ b.md l.val, w.md (b.coord l.val j) = v.md (b.coord l.val j))

def Cover (use : c.Label → Prop) (f : c.Label → c.World) :=
  ∀ w : c.World, ∃ l, use l ∧ c.Hit w (f l) l
end Plan
end E1189.Joint
