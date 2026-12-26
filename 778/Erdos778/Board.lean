import Erdos778.Bits

namespace Erdos778.Bits
open Finset

def free (r b i : ℕ) : Bool := decide (i < 45) && !((r ||| b).testBit i)
def claim (m i : ℕ) : ℕ := m ||| (1 <<< i)

theorem free_iff {r b i : ℕ} : free r b i = true ↔
    i < 45 ∧ cell i ∈ remaining (decode r) (decode b) := by
  by_cases hi : i < 45
  · rw [remaining,mem_sdiff,mem_union,mem_decode hi,mem_decode hi]
    simp [free,hi,Nat.testBit_or, show ¬(cell i).IsDiag from by simpa using cell_mem hi]
  · simp [free,hi]

theorem board_legal (r b : ℕ) : decode r ∪ decode b ⊆ boardEdges 10 :=
  union_subset (decode_sub _) (decode_sub _)

theorem decode_claim (m : ℕ) {i : ℕ} (hi : i < 45) :
    decode (claim m i) = insert (cell i) (decode m) := by
  have ind : indices (claim m i) = insert i (indices m) := by
    ext j
    simp only [mem_indices,claim,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq,mem_insert]
    grind
  rw [decode,ind,image_insert]
  rfl

theorem apart_of_test {r b : ℕ} (h : r &&& b = 0) :
    Disjoint (decode r) (decode b) := by
  refine disjoint_left.mpr ?_
  intro e er eb
  obtain ⟨i,hi,rfl⟩ := exists_cell (decode_sub _ er)
  have g := congrArg (fun m : ℕ => m.testBit i) h
  simp [Nat.testBit_and,(mem_decode hi).mp er,(mem_decode hi).mp eb] at g

theorem red_apart {r b i : ℕ} (hd : Disjoint (decode r) (decode b))
    (hi : free r b i = true) : Disjoint (decode (claim r i)) (decode b) := by
  obtain ⟨h,hf⟩ := free_iff.mp hi
  rw [decode_claim _ h]
  exact disjoint_insert_left.mpr ⟨fun g => (mem_sdiff.mp hf).2 (mem_union.mpr (Or.inr g)),hd⟩

theorem blue_apart {r b i : ℕ} (hd : Disjoint (decode r) (decode b))
    (hi : free r b i = true) : Disjoint (decode r) (decode (claim b i)) := by
  apply Disjoint.symm
  apply red_apart hd.symm
  simpa [free,Nat.or_comm] using hi

def fourSubsets := chooseVertices 10 4 (List.finRange 10)

def fours : Array ℕ := ((fourSubsets.filter fun s => s.card = 4).map fun s => mask (cliqueEdges s)).toArray

def hasFour (b j : ℕ) : Bool :=
  match fours[j]? with
  | none => false
  | some t => decide (t &&& b = t)

theorem decode_empty : decode 0 = ∅ := by
  have h : indices 0 = ∅ := by ext; simp
  simp [decode,h]

theorem hasFour_sound {b j : ℕ} (h : hasFour b j = true) : 4 ≤ score (decode b) := by
  unfold hasFour at h
  cases hz : fours[j]? with
  | none => simp [hz] at h
  | some t =>
    simp only [hz,decide_eq_true_eq] at h
    rw [fours,List.getElem?_toArray] at hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hz)
    have sz := of_decide_eq_true (List.mem_filter.mp hs).2
    have hc : (graphOf (decode b)).IsClique ↑s := by
      intro x hx y hy hxy
      refine ⟨?_,hxy⟩
      have hmem : s(x,y) ∈ boardEdges 10 := by
        rw [boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
        exact hxy
      obtain ⟨i,hi,he⟩ := exists_cell hmem
      have hm : cell i ∈ cliqueEdges s := mem_image.mpr
        ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,he.symm⟩
      have g := congrArg (fun m : ℕ => m.testBit i) h
      change s(x,y) ∈ decode b
      rw [←he,mem_decode hi]
      simpa [Nat.testBit_and,(testBit_mask _ hi).mpr hm] using g
    exact sz ▸ hc.card_le_cliqueNum

theorem red_all {r b : ℕ} (alive : ∃ i, free r b i = true)
    (hs : ∀ i, free r b i = true → Defend (decode (claim r i)) (decode b) true) :
    Defend (decode r) (decode b) false := by
  apply all_red
  · intro e he
    obtain ⟨i,hi,rfl⟩ := exists_cell (mem_sdiff.mp he).1
    simpa only [decode_claim r hi] using hs i (free_iff.mpr ⟨hi,he⟩)
  · intro hempty
    obtain ⟨i,hi⟩ := alive
    exact False.elim (notMem_empty _ (hempty ▸ (free_iff.mp hi).2 : cell i ∈ (∅ : Finset (Edge 10))))

theorem blue_one {r b i : ℕ} (hi : free r b i = true)
    (h : Defend (decode r) (decode (claim b i)) false) :
    Defend (decode r) (decode b) true := by
  rw [decode_claim _ (free_iff.mp hi).1] at h
  exact one_blue (free_iff.mp hi).2 h

end Erdos778.Bits

