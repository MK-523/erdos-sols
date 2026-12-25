import Random

/-!
# From finite rows of actual labels to numerical concentration

A label can be unavailable or choose a value which has already been
covered. In either case it need not contribute a hit.
-/
namespace E1189.Random
open Finset

variable {L V : Type} [DecidableEq V]

/-- Surviving values after the available single-medium classes. -/
def leftovers (values : Finset V) (row : Finset L) (atQ : L → V) :=
  values \ row.image atQ

theorem leftover_count (values : Finset V) (row : Finset L) (atQ : L → V) :
    values.card ≤ (leftovers values row atQ).card + row.card := by
  have bound : (row.image atQ ∩ values).card ≤ row.card :=
    (card_le_card inter_subset_left).trans card_image_le
  rw [leftovers,card_sdiff]
  omega

/-- The chosen medium residue ignores the restriction at the other
prime. Labels that do not meet the surviving values are harmless. -/
def matchesRow (seats : Finset V) (row : Finset L) (atQ : L → V) (u : ↥seats) :=
  (row.filter fun l => atQ l = u.val).card

theorem matches_count (seats : Finset V) (row : Finset L) (atQ : L → V) :
    (∑ u : ↥seats, matchesRow seats row atQ u) ≤ row.card := by
  simp only [matchesRow, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _l ∈ row, (1:ℕ) := by
      apply sum_le_sum
      intro l _
      by_cases h : atQ l ∈ seats
      · let u : ↥seats := ⟨atQ l,h⟩
        have eq : ∀ y : ↥seats, atQ l = y.val ↔ u = y := fun y =>
          ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
        simp [eq]
      · have ne : ∀ y : ↥seats, atQ l ≠ y.val := fun y e => h (e.symm ▸ y.property)
        simp [ne]
    _ = _ := by simp

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]

/-- All row sets here contain only the available labels.
Distinct labels may have been assigned identical residues. -/
structure Rows (P Q V L : Type) where
  values : Q → Finset V
  single : Q → Finset L
  singleRes : Q → L → V
  paired : P → Q → Finset L
  pairedRes : P → Q → L → V

namespace Rows

variable (a : Rows P Q V L)

def left (q : Q) := leftovers (a.values q) (a.single q) (a.singleRes q)

abbrev W (q : Q) := ↥(a.left q)

def hit (p : P) (q : Q) := matchesRow (a.left q) (a.paired p q) (a.pairedRes p q)

def pairs (p : P) (q : Q) := (a.paired p q).card

/-- Only numerical bounds on the sizes of available rows are needed.
The number of surviving residues, distribution of hits, and exceptional
outcomes are all derived. -/
structure Bounds (t : P → Q → ℕ) (h : P → ℕ) (r : Q → ℕ)
    (B : P → ℕ) (d m : ℕ) : Prop where
  rpos : ∀ q, 0 < r q
  single : ∀ q, (a.single q).card + r q ≤ (a.values q).card
  hi : ∀ q, (a.values q).card ≤ m
  paired : ∀ p q, (a.paired p q).card ≤ r q * t p q
  width : ∀ p q, r q * t p q ≤ B p
  mp : 0 < m
  dp : 0 < d
  bp : ∀ p, 0 < B p
  scale : ∀ p, 200 * (A t p + d * B p) ≤ h p
  degree : Fintype.card P * (1 + ∑ p, A t p) * m < 2^d

variable {a} {t : P → Q → ℕ} {h : P → ℕ} {r : Q → ℕ} {B : P → ℕ} {d m : ℕ}

omit [DecidableEq Q] in
theorem Bounds.valid (b : a.Bounds t h r B d m) :
    Valid a.hit t h r a.pairs B d m where
  rpos := b.rpos
  lo q := by
    rw [Fintype.card_coe]
    have lo := (b.single q).trans (leftover_count (a.values q) (a.single q) (a.singleRes q))
    unfold left
    omega
  hi q := by
    rw [Fintype.card_coe]
    exact (card_le_card sdiff_subset).trans (b.hi q)
  available := b.paired
  hits p q := matches_count _ _ _
  width p q := (b.paired p q).trans (b.width p q)
  mp := b.mp
  dp := b.dp
  bp := b.bp
  scale := b.scale
  degree := b.degree

theorem Bounds.full (b : a.Bounds t h r B d m) (some : ∀ q, ∃ p, 0 < t p q)
    (noDeficit : ∀ p, ∀ e : ℕ,
      ((outcomes a.W).card - (good a.hit h).card) * A t p * e < (outcomes a.W).card →
      (outcomes a.W).card * A t p * e <
        (∑ w ∈ outcomes a.W, X a.hit p w) * e + (outcomes a.W).card) :
    (∀ q, (a.single q).card + r q = (a.values q).card) ∧
    (∀ p q, (a.paired p q).card = r q * t p q) := by
  obtain ⟨first,second⟩ := b.valid.all some noDeficit
  refine ⟨fun q => le_antisymm (b.single q) ?_,second⟩
  have eq := first q
  change Fintype.card ↥(a.left q) = r q at eq
  rw [Fintype.card_coe,left] at eq
  have lo := leftover_count (a.values q) (a.single q) (a.singleRes q)
  omega

#print axioms matches_count
#print axioms Bounds.valid
#print axioms Bounds.full
end Rows
end E1189.Random

