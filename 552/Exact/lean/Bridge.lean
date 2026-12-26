import Quotient
import Matrix83

namespace E552
open PowerTrace

namespace Cycles93

variable {G : Rows} {u : W} {ν : Nat → Nat} {v : Nat → Int → Nat}
  (h : Valid93 G) (c : Cycles93 G u ν v)

include c

theorem parts : Partition93 u (cell v ν) := by
  refine ⟨c.nd, ?_, c.cover⟩
  intro i hi e
  have z := congrArg List.length e
  simp only [cell,List.length_map,List.length_range,List.length_nil] at z
  have := c.lower i hi
  omega

theorem atZero {i : Nat} (hi : i ∈ u) : v i 0 ∈ cell v ν i := by
  have := c.lower i hi
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

private theorem injectPos {i : Nat} (hi : i ∈ u) {a b : Nat} (ha : a < ν i) (hb : b < ν i)
    (e : v i a = v i b) : a = b := by
  have nd := c.parts.clean i hi
  unfold cell at nd
  have sep := List.pairwise_iff_getElem.mp (List.pairwise_map.mp nd)
  simp only [List.length_range,List.getElem_range] at sep
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (sep a b ha hb lt e)
  · exact eq
  · exact False.elim (sep b a hb ha gt e.symm)

private theorem reducePos {i : Nat} (hi : i ∈ u) (x : Nat) :
    v i x = v i (↑(x % ν i)) := by
  have repeatAt (k : Nat) : v i (↑(x % ν i + ν i * k)) = v i (↑(x % ν i)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, Int.natCast_add, c.period i hi, ih]
  have eq := repeatAt (x / ν i)
  rwa [Nat.mod_add_div] at eq

private theorem sameMod {i : Nat} (hi : i ∈ u) (a b : Nat)
    (e : v i a = v i b) : a % ν i = b % ν i := by
  have pos : 0 < ν i := by have := c.lower i hi; omega
  apply c.injectPos hi (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  rwa [← c.reducePos hi a,← c.reducePos hi b]

include h

theorem waves : ∀ i ∈ u, ∀ j ∈ u, WaveBlock (ν i) (ν j) (waveBit G v i j) := by
  intro i hi j hj
  have ilo := c.lower i hi
  have jlo := c.lower j hj
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro a b
    unfold waveBit blockBit
    rw [Int.natCast_add,c.period i hi]
  · intro a b
    unfold waveBit blockBit
    rw [Int.natCast_add,c.period j hj]
  · intro a b
    have eq := block_wave h.g h.u h.reg (by decide) (c.idx i hi) (c.idx j hj)
      (↑(a + 1)) (↑(b + 1))
    rw [show (↑(a+1) : Int) - 1 = a by omega,show (↑(b+1) : Int) - 1 = b by omega,
      show (↑(a+1) : Int) + 1 = ↑(a+2) by omega,show (↑(b+1) : Int) + 1 = ↑(b+2) by omega] at eq
    unfold waveBit
    rw [Nat.add_comm]
    exact eq

omit h c in
private theorem rowCount (i j t : Nat) :
    overlap (cell v ν j) (G (v i t)) =
    ((List.range (ν j)).map (waveBit G v i j t)).sum := by
  rw [← totalMembership]
  unfold cell total
  rw [List.map_map]
  rfl

theorem countsCoarse : Counts G u (cell v ν) (coarse G ν v) := by
  intro i hi x hx j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact (rowCount i j a).trans (((waves h c i hi j hj).rowSums a 0).trans (rowCount i j 0).symm)

private theorem rect {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) :
    NoRectangle (ν i) (ν j) (waveBit G v i j) := by
  intro a b x y ax ay bx by'
  by_cases e : v i a = v i b
  · exact .inl (c.sameMod hi a b e)
  right
  apply c.sameMod hj
  simp only [waveBit,blockBit,ite_eq_left_iff,Nat.zero_ne_one,imp_false,Decidable.not_not] at ax ay bx by'
  exact h.u _ ((c.idx i hi).bound a) _ ((c.idx i hi).bound b) e _ ax bx _ ay by'

private theorem links {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) (pos : 0 < coarse G ν v i j) :
    ν i ∣ ν j ∨ ν j ∣ ν i := by
  apply (waves h c i hi j hj).comparable (rect h c hi hj)
  unfold coarse overlap at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨0,k,if_pos (of_decide_eq_true hit)⟩

private theorem sparse {i : Nat} (hi : i ∈ u) (t : Nat) (ht : 0 < t) (lt : t < ν i) :
    total u (fun j => if ν j ∣ t then coarse G ν v i j else 0) ≤ 1 := by
  let x := v i 0
  let y := v i t
  let both := (G x).filter (fun z => decide (z ∈ G y))
  have hx : x < 93 := (c.idx i hi).bound _
  have hy : y < 93 := (c.idx i hi).bound _
  have ne : x ≠ y := fun e => Nat.ne_of_lt ht (c.injectPos hi (Nat.lt_trans ht lt) lt e)
  have size : both.length ≤ 1 := common_le_one h.g h.u x hx y hy ne
  have bound : total u (fun j => overlap (cell v ν j) both) ≤ 1 := by
    rw [c.parts.sumOverlap, overlap_symm c.parts.flatClean
      ((h.g.nodup x hx).sublist List.filter_sublist)]
    exact Nat.le_trans (List.length_filter_le _ _) size
  refine Nat.le_trans (total_mono ?_) bound
  intro j hj
  by_cases d : ν j ∣ t
  · rw [if_pos d]
    have shared (z : Nat) (hz : z ∈ cell v ν j) (edge : z ∈ G x) : z ∈ G y := by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
      have base : waveBit G v i j 0 b = 1 := if_pos edge
      have rep (k : Nat) : waveBit G v i j (ν j * k) b = 1 := by
        induction k with
        | zero => simpa using base
        | succ k ih => rw [Nat.mul_succ, (waves h c i hi j hj).extraRow, ih]
      obtain ⟨k,hk⟩ := d
      have e := rep k
      rw [← hk] at e
      unfold waveBit blockBit at e
      simpa using e
    unfold coarse
    rw [← totalMembership, ← totalMembership]
    apply total_mono
    intro z hz
    by_cases edge : z ∈ G x
    · have hit : z ∈ both := List.mem_filter.mpr ⟨edge,decide_eq_true (shared z hz edge)⟩
      change (if z ∈ G x then 1 else 0) ≤ _
      simp [edge,hit]
    · exact Nat.le_trans (Nat.le_of_eq (if_neg edge)) (Nat.zero_le _)
  · rw [if_neg d]
    exact Nat.zero_le _

private theorem defectAtZero {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) :
    overlap (cell v ν j) (defect 93 G (v i 0)) = if i = j then 2 else 0 := by
  have low := c.lower i hi
  have contained : defect 93 G (v i 0) ⊆ cell v ν i := by
    intro z hz
    rw [((c.idx i hi).around 0).mem_iff] at hz
    rcases List.mem_cons.mp hz with e | e
    · refine List.mem_map.mpr ⟨ν i - 1,List.mem_range.mpr (by omega),?_⟩
      rw [e,show (↑(ν i - 1) : Int) = 0 - 1 + ↑(ν i) by omega,c.period i hi]
    · exact List.mem_map.mpr ⟨1,List.mem_range.mpr (by omega),(List.mem_singleton.mp e).symm⟩
  rw [overlap_symm (c.parts.clean j hj) ((defect_simple h.g).nodup _ ((c.idx i hi).bound _))]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    unfold overlap
    rw [List.filter_eq_self.mpr (fun _ hz => decide_eq_true (contained hz))]
    exact (defect93 h.g h.u h.reg).2.1 _ ((c.idx i hi).bound _)
  · rw [if_neg e]
    exact overlap_zero.mpr fun _ hz hj' => e (c.parts.disjoint hi hj (contained hz) hj')

theorem dataCoarse : CycleData u ν (coarse G ν v) := by
  have cnt := countsCoarse h c
  have len (i : Nat) : (cell v ν i).length = ν i := by simp [cell]
  refine ⟨c.nd, c.lower, ?_, quotientRows h c.parts cnt, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [len] using c.parts.totalSize
  · intro i hi j hj
    have q := quotientSquare h c.parts cnt i hi _ (c.atZero hi) j hj
    rw [defectAtZero h c hi hj, len] at q
    split <;> split at q <;> omega
  · intro i hi
    apply cycle_at_most_two h.g h.u h.reg (by decide) (by decide) (c.idx i hi) 0
      (cell v ν i) (c.parts.clean i hi)
    intro x hx
    obtain ⟨a,_,eq⟩ := List.mem_map.mp hx
    exact ⟨a,eq⟩
  · simpa only [len] using quotientBalance h c.parts cnt
  · exact fun _ hi _ hj => links h c hi hj
  · exact fun _ hi => sparse h c hi

end Cycles93

end E552
#print axioms E552.Cycles93.dataCoarse

