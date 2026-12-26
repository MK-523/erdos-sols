import Erdos778.FastPerm
import Erdos778.Board

/-! # Reducing the ten-vertex game to four positions

After renaming Alice's first edge to 01, Bob takes 23. The second
red edge can join the two pairs, go from either pair to an unused
vertex, or lie entirely among unused vertices. -/
namespace Erdos778.Bits
open Finset

/-- Send two given endpoints to two specified positions, in order. -/
private def send (a b x y : Fin 10) : Equiv.Perm (Fin 10) :=
  let p := Equiv.swap a x
  p.trans (Equiv.swap (p b) y)

private def normalizeSecond (x y : Fin 10) : Equiv.Perm (Fin 10) :=
  let a := min x y
  let b := max x y
  if b < 4 then send a b 0 2
  else if a < 2 then send a b 0 4
  else if a < 4 then send a b 2 4
  else send a b 4 5

set_option maxHeartbeats 2000000 in
private theorem checkFirst :
    ∀ a b : Fin 10, a ≠ b → Sym2.map (⇑(send a b 0 1)) s(a,b) = cell 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checkSecond :
    ∀ a b : Fin 10, a ≠ b → s(a,b) ≠ cell 0 → s(a,b) ≠ cell 5 →
      let f := Sym2.map (⇑(normalizeSecond a b))
      f (cell 0) = cell 0 ∧ f (cell 5) = cell 5 ∧
      (f s(a,b) = cell 1 ∨ f s(a,b) = cell 6 ∨
       f s(a,b) = cell 8 ∨ f s(a,b) = cell 14) := by
  decide +kernel

private theorem first_edge (e : Edge 10) (he : e ∈ boardEdges 10) :
    ∃ p : Equiv.Perm (Fin 10), Sym2.map (⇑p) e = cell 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [boardEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.top_adj] at he
    exact ⟨_, checkFirst a b he⟩

private theorem second_edge (e : Edge 10) (he : e ∈ boardEdges 10)
    (h0 : e ≠ cell 0) (h5 : e ≠ cell 5) :
    ∃ p : Equiv.Perm (Fin 10),
      Sym2.map (⇑p) (cell 0) = cell 0 ∧ Sym2.map (⇑p) (cell 5) = cell 5 ∧
      (Sym2.map (⇑p) e = cell 1 ∨ Sym2.map (⇑p) e = cell 6 ∨
       Sym2.map (⇑p) e = cell 8 ∨ Sym2.map (⇑p) e = cell 14) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [boardEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.top_adj] at he
    exact ⟨normalizeSecond a b, checkSecond a b he h0 h5⟩

private theorem red_mask : decode 1 = {cell 0} := by
  change decode (claim 0 0) = _
  rw [decode_claim 0 (by decide), decode_empty]
  simp

private theorem blue_mask : decode 32 = {cell 5} := by
  change decode (claim 0 5) = _
  rw [decode_claim 0 (by decide), decode_empty]
  simp

private theorem two_red {i : ℕ} (hi : i < 45) :
    decode (1 ||| (1 <<< i)) = insert (cell i) {cell 0} := by
  change decode (claim 1 i) = _
  rw [decode_claim 1 hi, red_mask]

/-- The four representatives have red edges 01 and one of 02, 04, 24,
45, with blue edge 23. It is Bob's turn in every representative. -/
theorem openings
    (h02 : Defend (decode (1 ||| (1 <<< 1))) (decode 32) true)
    (h04 : Defend (decode (1 ||| (1 <<< 6))) (decode 32) true)
    (h24 : Defend (decode (1 ||| (1 <<< 8))) (decode 32) true)
    (h45 : Defend (decode (1 ||| (1 <<< 14))) (decode 32) true) :
    ¬ AliceWinsClique 10 := by
  rw [two_red (i := 1) (by decide), blue_mask] at h02
  rw [two_red (i := 6) (by decide), blue_mask] at h04
  rw [two_red (i := 8) (by decide), blue_mask] at h24
  rw [two_red (i := 14) (by decide), blue_mask] at h45
  have h23 : Defend (decode 1) (decode 32) false := by
    apply red_all ⟨1,by decide⟩
    intro i hi
    obtain ⟨hlt,hfree⟩ := free_iff.mp hi
    have h := (mem_sdiff.mp hfree).2
    rw [red_mask, blue_mask, mem_union, mem_singleton, mem_singleton] at h
    obtain ⟨p,h0,h5,g⟩ := second_edge (cell i) (cell_mem hlt)
      (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    apply defend_perm p
    rw [decode_claim 1 hlt, red_mask, blue_mask]
    simp only [permute, image_insert, image_singleton, h0, h5]
    rcases g with g | g | g | g
    · rw [g]
      exact h02
    · rw [g]
      exact h04
    · rw [g]
      exact h24
    · rw [g]
      exact h45
  have h01 : Defend (decode 1) (decode 0) true :=
    blue_one (i := 5) (by decide) h23
  apply (defend_start 10).mp
  rw [← decode_empty]
  apply red_all ⟨0,by decide⟩
  intro i hi
  have hlt := (free_iff.mp hi).1
  obtain ⟨p,hp⟩ := first_edge (cell i) (cell_mem hlt)
  apply defend_perm p
  rw [decode_claim 0 hlt, decode_empty]
  rw [red_mask, decode_empty] at h01
  simpa [permute, hp] using h01

end Erdos778.Bits

