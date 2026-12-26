import PackedFamily

/-! # Direct indexing in the sum of products

Sort schedules lexicographically by (prime, exponent index), and sort each
row numerically. The schedules give consecutive blocks of lengths equal
to the products of their row sizes. Inside each block, row zero is the
least significant mixed-radix digit. Empty blocks are allowed.

The numeric inputs of the indexing construction are schedule and row
sizes. Neither a sort of all tuples nor a traversal of the full product
is involved in the indexing equivalence.
-/
namespace E1189.PackedFamily
open Finset Short
set_option maxHeartbeats 300000

/-- Length of a schedule block. -/
def blockSize (n : ℕ) (xs : List Ax) : ℕ :=
  ∏ i : Fin n, (choices n xs i).card

/-- Total number of raw codes, calculated without forming the product sets. -/
def volume (n : ℕ) : ℕ :=
  ∑ xs ∈ schedules n, blockSize n xs

/-- A schedule together with one member of each of its rows. -/
abbrev Blocks (n : ℕ) := (xs : schedules n) × ((i : Fin n) → ↥(choices n xs i))

def flatten (n : ℕ) : Blocks n ≃ ↥(raw n) where
  toFun b := ⟨(b.1.val, fun i => (b.2 i).val), mem_raw.mpr ⟨b.1.property, fun i => (b.2 i).property⟩⟩
  invFun c := ⟨⟨c.val.1,(mem_raw.mp c.property).1⟩,
    fun i => ⟨c.val.2 i,(mem_raw.mp c.property).2 i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_card (n : ℕ) :
    (raw n).card = ∑ xs ∈ schedules n, ∏ i : Fin n, (choices n xs i).card := by
  have h := Fintype.card_congr (flatten n).symm
  rw [Fintype.card_coe, Fintype.card_sigma] at h
  simp only [Fintype.card_pi, Fintype.card_coe] at h
  exact h.trans (sum_coe_sort _ (fun xs => ∏ i : Fin n, (choices n xs i).card))

section
local instance : LinearOrder Ax := inferInstanceAs (LinearOrder (ℕ ×ₗ ℕ))

/-- Rank a schedule in lexicographic order, including the empty schedule. -/
def wordIndex (n : ℕ) : Fin (schedules n).card ≃ ↥(schedules n) :=
  ((schedules n).orderIsoOfFin rfl).toEquiv
end

abbrev lengths (n : ℕ) (j : Fin (schedules n).card) : ℕ := blockSize n (wordIndex n j)

theorem volume_eq (n : ℕ) : volume n = ∑ j, lengths n j := by
  exact (sum_coe_sort (schedules n) (blockSize n)).symm.trans
    ((wordIndex n).sum_comp (fun xs => blockSize n xs.val)).symm

/-- Inside one schedule use division and remainder in the respective row bases. -/
def rowIndex (n : ℕ) (xs : List Ax) :
    Fin (blockSize n xs) ≃ ((i : Fin n) → ↥(choices n xs i)) :=
  calc
    Fin (blockSize n xs) ≃ ((i : Fin n) → Fin (choices n xs i).card) :=
      finPiFinEquiv.symm
    _ ≃ ((i : Fin n) → ↥(choices n xs i)) :=
      Equiv.piCongrRight fun i => ((choices n xs i).orderIsoOfFin rfl).toEquiv

/-- Split an index at the schedule boundaries and decode the digits locally. -/
def volumeBook (n : ℕ) : Fin (volume n) ≃ ↥(raw n) :=
  calc
    Fin (volume n) ≃ Fin (∑ j, lengths n j) := finCongr (volume_eq n)
    _ ≃ ((j : Fin (schedules n).card) × Fin (lengths n j)) := finSigmaFinEquiv.symm
    _ ≃ ((xs : schedules n) × Fin (blockSize n xs)) :=
      (wordIndex n).sigmaCongrLeft (β := fun xs : schedules n => Fin (blockSize n xs.val))
    _ ≃ Blocks n := Equiv.sigmaCongrRight fun xs => rowIndex n xs
    _ ≃ ↥(raw n) := flatten n

/-- The same index book with the domain written as the cardinality of raw codes. -/
def book (n : ℕ) : Fin (raw n).card ≃ ↥(raw n) :=
  (finCongr (raw_card n)).trans (volumeBook n)

#print axioms raw_card
#print axioms volumeBook
#print axioms book
end E1189.PackedFamily
