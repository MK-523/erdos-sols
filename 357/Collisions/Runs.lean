import CollisionCount

/-! Two complete intervals of terms give a nonadjacent collision.
The first block has six terms, the second five. Both sum to 30*t+15. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2200000

variable {S : ℕ → ℕ} {m n t : ℕ}

private lemma runOrder (g : Increasing S m n) {i j : ℕ} (hi : i < m)
    (lt : S (i+1) - S i < S (j+1) - S j) : i < j := by
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    omega
  · have := g.inc _ _ h hi
    omega

private lemma runStep (g : Increasing S m n) {i v : ℕ} (hi : i < m)
    (cur : S (i+1) - S i = v)
    (nxt : v+1 ∈ (range m).image (fun j => S (j+1)-S j)) :
    i+1 < m ∧ S (i+1+1) - S (i+1) = v+1 := by
  obtain ⟨j,hj,r⟩ := mem_image.mp nxt
  have jm := mem_range.mp hj
  have ij : i < j := runOrder g hi (by omega)
  have e : i+1 = j := by
    by_contra ne
    have := g.inc i (i+1) (by omega) (by omega)
    have := g.inc (i+1) j (by omega) jm
    omega
  rw [e]
  exact ⟨jm,r⟩

/-- The completed runs 5t,...,5t+5 and 6t+1,...,6t+5 yield two
equal blocks separated by at least one term. -/
theorem runs (g : Increasing S m n) (ht : 20 ≤ t)
    (left : ∀ z ∈ Icc (5*t) (5*t+5), z ∈ (range m).image (fun i => S (i+1)-S i))
    (right : ∀ z ∈ Icc (6*t+1) (6*t+5), z ∈ (range m).image (fun i => S (i+1)-S i))
    (gap : ∃ z ∈ (range m).image (fun i => S (i+1)-S i), 5*t+5 < z ∧ z < 6*t+1) :
    ∃ l ≤ m, S l - S (l-1) = 6*t+5 ∧
      ∃ i j p, i < j ∧ j < p ∧ p+2 ≤ l ∧ S j-S i = S l-S p := by
  obtain ⟨i,im,a0⟩ := mem_image.mp (left (5*t) (mem_Icc.mpr (by omega)))
  have hi := mem_range.mp im
  obtain ⟨i1,a1⟩ := runStep g hi a0 (left _ (mem_Icc.mpr (by omega)))
  obtain ⟨i2,a2⟩ := runStep g i1 a1 (left _ (mem_Icc.mpr (by omega)))
  obtain ⟨i3,a3⟩ := runStep g i2 a2 (left _ (mem_Icc.mpr (by omega)))
  obtain ⟨i4,a4⟩ := runStep g i3 a3 (left _ (mem_Icc.mpr (by omega)))
  obtain ⟨i5,a5⟩ := runStep g i4 a4 (left _ (mem_Icc.mpr (by omega)))
  change S (i+1)-S i = 5*t at a0
  change S (i+2)-S (i+1) = 5*t+1 at a1
  change S (i+3)-S (i+2) = 5*t+2 at a2
  change S (i+4)-S (i+3) = 5*t+3 at a3
  change S (i+5)-S (i+4) = 5*t+4 at a4
  change S (i+6)-S (i+5) = 5*t+5 at a5
  have first : S (i+6)-S i = 30*t+15 := by omega
  obtain ⟨p,pm,b0⟩ := mem_image.mp (right (6*t+1) (mem_Icc.mpr (by omega)))
  have hp := mem_range.mp pm
  obtain ⟨p1,b1⟩ := runStep g hp b0 (right _ (mem_Icc.mpr (by omega)))
  obtain ⟨p2,b2⟩ := runStep g p1 b1 (right _ (mem_Icc.mpr (by omega)))
  obtain ⟨p3,b3⟩ := runStep g p2 b2 (right _ (mem_Icc.mpr (by omega)))
  obtain ⟨p4,b4⟩ := runStep g p3 b3 (right _ (mem_Icc.mpr (by omega)))
  change S (p+1)-S p = 6*t+1 at b0
  change S (p+2)-S (p+1) = 6*t+2 at b1
  change S (p+3)-S (p+2) = 6*t+3 at b2
  change S (p+4)-S (p+3) = 6*t+4 at b3
  change S (p+5)-S (p+4) = 6*t+5 at b4
  have last : S (p+5)-S p = 30*t+15 := by omega
  obtain ⟨z,hz,lo,up⟩ := gap
  obtain ⟨q,qm,eq⟩ := mem_image.mp hz
  have iq : i+5 < q := runOrder g (i:=i+5) i5 (by rw [a5,eq]; exact lo)
  have qp : q < p := runOrder g (mem_range.mp qm) (by omega)
  exact ⟨p+5,p4,b4,i,i+6,p,by omega,by omega,by omega,first.trans last.symm⟩

#print axioms runs
end Credit357
