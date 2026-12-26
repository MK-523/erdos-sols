import Erdos778.Certificate

/-! # The 45 edges of the ten-vertex board as bits -/
namespace Erdos778.Bits
open Finset

def cells : List (Edge 10) := [
  s((0 : Fin 10),(1 : Fin 10)),
  s((0 : Fin 10),(2 : Fin 10)),
  s((1 : Fin 10),(2 : Fin 10)),
  s((0 : Fin 10),(3 : Fin 10)),
  s((1 : Fin 10),(3 : Fin 10)),
  s((2 : Fin 10),(3 : Fin 10)),
  s((0 : Fin 10),(4 : Fin 10)),
  s((1 : Fin 10),(4 : Fin 10)),
  s((2 : Fin 10),(4 : Fin 10)),
  s((3 : Fin 10),(4 : Fin 10)),
  s((0 : Fin 10),(5 : Fin 10)),
  s((1 : Fin 10),(5 : Fin 10)),
  s((2 : Fin 10),(5 : Fin 10)),
  s((3 : Fin 10),(5 : Fin 10)),
  s((4 : Fin 10),(5 : Fin 10)),
  s((0 : Fin 10),(6 : Fin 10)),
  s((1 : Fin 10),(6 : Fin 10)),
  s((2 : Fin 10),(6 : Fin 10)),
  s((3 : Fin 10),(6 : Fin 10)),
  s((4 : Fin 10),(6 : Fin 10)),
  s((5 : Fin 10),(6 : Fin 10)),
  s((0 : Fin 10),(7 : Fin 10)),
  s((1 : Fin 10),(7 : Fin 10)),
  s((2 : Fin 10),(7 : Fin 10)),
  s((3 : Fin 10),(7 : Fin 10)),
  s((4 : Fin 10),(7 : Fin 10)),
  s((5 : Fin 10),(7 : Fin 10)),
  s((6 : Fin 10),(7 : Fin 10)),
  s((0 : Fin 10),(8 : Fin 10)),
  s((1 : Fin 10),(8 : Fin 10)),
  s((2 : Fin 10),(8 : Fin 10)),
  s((3 : Fin 10),(8 : Fin 10)),
  s((4 : Fin 10),(8 : Fin 10)),
  s((5 : Fin 10),(8 : Fin 10)),
  s((6 : Fin 10),(8 : Fin 10)),
  s((7 : Fin 10),(8 : Fin 10)),
  s((0 : Fin 10),(9 : Fin 10)),
  s((1 : Fin 10),(9 : Fin 10)),
  s((2 : Fin 10),(9 : Fin 10)),
  s((3 : Fin 10),(9 : Fin 10)),
  s((4 : Fin 10),(9 : Fin 10)),
  s((5 : Fin 10),(9 : Fin 10)),
  s((6 : Fin 10),(9 : Fin 10)),
  s((7 : Fin 10),(9 : Fin 10)),
  s((8 : Fin 10),(9 : Fin 10))]

def cell (i : ℕ) : Edge 10 := cells[i]?.getD s((0 : Fin 10),(1 : Fin 10))

def full : ℕ := 2^45 - 1

def indices (m : ℕ) : Finset ℕ := (range 45).filter fun i => m.testBit i

def decode (m : ℕ) : Finset (Edge 10) := (indices m).image cell

theorem decode_eq_image (m : ℕ) : decode m = (indices m).image cell := rfl

def mask (s : Finset (Edge 10)) : ℕ :=
  ((List.range 45).filter fun i => cell i ∈ s).foldr (fun i m => (1 <<< i) ||| m) 0

@[simp] theorem mem_indices {m i : ℕ} :
    i ∈ indices m ↔ i < 45 ∧ m.testBit i = true := by simp [indices]

set_option maxHeartbeats 4000000
private theorem distinct : ∀ i j : Fin 45, cell i.val = cell j.val → i = j := by
  decide +kernel

private theorem complete : ∀ i j : Fin 10, i ≠ j → ∃ k : Fin 45, cell k.val = s(i,j) := by
  decide +kernel

private theorem nodiag : ∀ i : Fin 45, ¬ (cell i.val).IsDiag := by
  decide +kernel

theorem cell_inj {i j : ℕ} (hi : i < 45) (hj : j < 45) (h : cell i = cell j) : i = j :=
  congrArg Fin.val (distinct ⟨i,hi⟩ ⟨j,hj⟩ h)

theorem mem_decode {i m : ℕ} (hi : i < 45) :
    cell i ∈ decode m ↔ m.testBit i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,hc⟩ := mem_image.mp h
    obtain ⟨hj',hb⟩ := mem_indices.mp hj
    rwa [←cell_inj hj' hi hc]
  · intro h
    exact mem_image_of_mem cell (mem_indices.mpr ⟨hi,h⟩)

open SimpleGraph

theorem exists_cell {e : Edge 10} (h : e ∈ boardEdges 10) :
    ∃ i : ℕ, i < 45 ∧ cell i = e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [boardEdges,mem_edgeFinset,mem_edgeSet,top_adj] at h
    obtain ⟨k,hk⟩ := complete x y h
    exact ⟨k,k.isLt,hk⟩

theorem cell_mem {i : ℕ} (hi : i < 45) : cell i ∈ boardEdges 10 := by
  have nd : ¬ (cell i).IsDiag := nodiag ⟨i, hi⟩
  generalize cell i = e at *
  induction e using Sym2.ind with
  | _ x y =>
    rw [boardEdges,mem_edgeFinset,mem_edgeSet,top_adj]
    exact nd

theorem decode_sub (m : ℕ) : decode m ⊆ boardEdges 10 := by
  intro x hx
  obtain ⟨i,hm,rfl⟩ := mem_image.mp hx
  exact cell_mem (mem_indices.mp hm).1

private theorem fold_bits (l : List ℕ) (i : ℕ) :
    (l.foldr (fun j m => (1 <<< j) ||| m) (0 : ℕ)).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    rw [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := j) (b := i)]

theorem bit_mask_iff (s : Finset (Edge 10)) (i : ℕ) :
    (mask s).testBit i = true ↔ i < 45 ∧ cell i ∈ s := by
  simp [mask,fold_bits]

theorem testBit_mask (s : Finset (Edge 10)) {i : ℕ} (hi : i < 45) :
    (mask s).testBit i = true ↔ cell i ∈ s := by
  simp [bit_mask_iff,hi]

theorem mask_lt (s : Finset (Edge 10)) : mask s < 2^45 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_lt.mpr hi ((bit_mask_iff _ _).mp h).1

theorem bit_full {i : ℕ} (hi : i < 45) : full.testBit i = true := by
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true hi]

end Erdos778.Bits
