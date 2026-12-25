import Gates
import Boundary
import Tester

/-!
# Reassignment on a finite product

A Grid represents one reassignment over one surviving base residue.
The type ι indexes groups, P indexes large primes, α i is the gate alphabet,
S is a common selector-pattern type, W is the outcome space (the product of
the medium alphabets) and V is a common large-prime value type.
-/
namespace E1189.Force
open Finset

structure Grid (ι P : Type) (α : ι → Type) (S W V : Type) where
  group : P → ι
  z : ∀ i, α i
  missed : Finset (∀ i, α i)
  sel : ι → Finset S
  eligible : (i : ι) → P → α i → S → Prop
  D : (∀ i, α i) → (ι → S) → W → P → Finset V
  B : P → P → Finset (V × V)
  R : P → ℕ
  d : P → ℕ
  A : P → ℕ
  missing : P → ℕ
  pins : P → P → ℕ
  X : P → W → ℕ
  Ω : Finset W
  good : Finset W

variable {ι P : Type} {α : ι → Type} {S W V : Type}
variable (g : Grid ι P α S W V)

def full (i : ι) (a : α i) : Prop :=
  ∀ s ∈ g.sel i, ∃ p, g.group p = i ∧ g.eligible i p a s

def active (w : ∀ i, α i) (s : ι → S) (p : P) : Prop :=
  g.eligible (g.group p) p (w (g.group p)) (s (g.group p))

def residual (p : P) (o : W) : ℕ :=
  g.R p + g.A p + g.missing p - g.X p o

variable [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [∀ i, Fintype (α i)]

def fiber (i : ι) : Finset P := univ.filter fun p => g.group p = i

/-- Local separation, row counts, arithmetic bounds and coverage, without
any hypothesis of gate saturation, single-row necessity or pair fullness. -/
structure Valid : Prop where
  glower : (Gates.designated g.z).card ≤ g.missed.card
  nonempty : ∀ i, (fiber g i).Nonempty
  slower : ∀ i, (fiber g i).card ≤ (g.sel i).card
  unique : ∀ i p, g.group p = i → ∀ a b s t,
    g.eligible i p a s → g.eligible i p b t → a = b ∧ s = t
  sub : g.good ⊆ g.Ω
  budget : ∀ p, (∑ o ∈ g.Ω, g.X p o) ≤ g.Ω.card * g.A p
  rare : (g.Ω.card - g.good.card) * (1 + ∑ p, g.A p) < g.Ω.card
  positive : ∀ p, 0 < g.R p
  tester : ∀ p, ∃ q, g.group p ≠ g.group q ∧ ∀ o ∈ g.good, g.X q o = 0
  symm : Gate.SymmetricOn g.B univ
  counts : ∀ p q, p ≠ q →
    (g.B p q).card ≤ g.pins p q ∧ g.pins p q ≤ g.R p * g.R q
  dpos : ∀ p, 0 < g.d p
  small : ∀ p, 4 * (g.R p : ℚ) * (∑ q, (g.R q : ℚ) / g.d q) ≤ g.d p
  space : ∀ w ∈ g.missed, ∀ s, (∀ i, s i ∈ g.sel i) → ∀ o ∈ g.good,
    ∀ p, ¬ active g w s p → ∀ F : Finset P, F.card ≤ 2 →
      g.d p + g.R p * (∑ q ∈ F, g.R q) ≤ (g.D w s o p).card
  account : ∀ w ∈ g.missed, ∀ s, (∀ i, s i ∈ g.sel i) → ∀ o ∈ g.good,
    ∀ p, g.R p + g.A p + g.missing p ≤ (g.D w s o p).card + g.X p o
  cover : ∀ w ∈ g.missed, ∀ s, (∀ i, s i ∈ g.sel i) → ∀ o ∈ g.good,
    ¬ ∃ f, Gate.Avoids (g.D w s o) g.B univ f

/-- All forced equalities and the scaled inequalities excluding deficits. -/
structure Rigid : Prop where
  gates : g.missed.card = (Gates.designated g.z).card
  selectors : ∀ i, (g.sel i).card = (fiber g i).card
  fullGate : ∀ i, ∃! a, full g i a
  gateIff : ∀ w, w ∈ g.missed ↔ Gates.two (full g) w
  available : ∀ p, g.missing p = 0
  noDeficit : ∀ p, ∀ d : ℕ, (g.Ω.card - g.good.card) * g.A p * d < g.Ω.card →
    g.Ω.card * g.A p * d < (∑ w ∈ g.Ω, g.X p w) * d + g.Ω.card
  simultaneous : ∃ o ∈ g.good, ∀ p, g.X p o = g.A p
  pairs : ∀ p q, g.group p ≠ g.group q → g.pins p q = g.R p * g.R q

end E1189.Force

