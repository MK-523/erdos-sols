import Runs

/-! The six terms in a punctured interval and a later five-term interval
both sum to 30*t. The missing central term is excluded explicitly. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2200000

variable {S : ℕ → ℕ} {m n t : ℕ}

private lemma repairedOrder (g : Increasing S m n) {i j : ℕ} (hi : i < m)
    (lt : S (i+1) - S i < S (j+1) - S j) : i < j := by
  rcases lt_trichotomy i j with h|h|h
  · exact h
  · subst j
    omega
  · have := g.inc _ _ h hi
    omega

private lemma repairedStep (g : Increasing S m n) {i v w : ℕ}
    (hole : 5*t ∉ (range m).image (fun j => S (j+1)-S j))
    (hi : i < m) (cur : S (i+1)-S i = v)
    (nxt : w ∈ (range m).image (fun j => S (j+1)-S j))
    (step : v < w ∧ ∀ z, v < z → z < w → z = 5*t) :
    i+1 < m ∧ S (i+1+1)-S (i+1) = w := by
  obtain ⟨j,hj,r⟩ := mem_image.mp nxt
  have jm := mem_range.mp hj
  have ij : i < j := repairedOrder g hi (by rw [cur,r]; exact step.1)
  have e : i+1 = j := by
    by_contra ne
    have a := g.inc i (i+1) (by omega) (by omega)
    have b := g.inc (i+1) j (by omega) jm
    rw [cur] at a
    rw [r] at b
    exact hole (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),step.2 _ a b⟩)
  rw [e]
  exact ⟨jm,r⟩

/-- A missing middle term makes 5t−1 and 5t+1 consecutive, restoring
a six-term block equal to the five-term block centered at 6t. -/
theorem repaired_runs (g : Increasing S m n) (ht : 20 ≤ t)
    (left : ∀ z ∈ Icc (5*t-3) (5*t+3), z ≠ 5*t →
      z ∈ (range m).image (fun i => S (i+1)-S i))
    (hole : 5*t ∉ (range m).image (fun i => S (i+1)-S i))
    (right : ∀ z ∈ Icc (6*t-2) (6*t+2), z ∈ (range m).image (fun i => S (i+1)-S i))
    (gap : ∃ z ∈ (range m).image (fun i => S (i+1)-S i), 5*t+3 < z ∧ z < 6*t-2) :
    ∃ l ≤ m, S l - S (l-1) = 6*t+2 ∧
      ∃ i j p, i < j ∧ j < p ∧ p+2 ≤ l ∧ S j-S i = S l-S p := by
  obtain ⟨i,im,a0⟩ := mem_image.mp (left (5*t-3) (mem_Icc.mpr (by omega)) (by omega))
  have hi := mem_range.mp im
  obtain ⟨i1,a1⟩ := repairedStep g hole hi a0
    (left (5*t-2) (mem_Icc.mpr (by omega)) (by omega)) (by constructor <;> omega)
  obtain ⟨i2,a2⟩ := repairedStep g hole i1 a1
    (left (5*t-1) (mem_Icc.mpr (by omega)) (by omega)) (by constructor <;> omega)
  obtain ⟨i3,a3⟩ := repairedStep g hole i2 a2
    (left (5*t+1) (mem_Icc.mpr (by omega)) (by omega)) (by constructor <;> omega)
  obtain ⟨i4,a4⟩ := repairedStep g hole i3 a3
    (left (5*t+2) (mem_Icc.mpr (by omega)) (by omega)) (by constructor <;> omega)
  obtain ⟨i5,a5⟩ := repairedStep g hole i4 a4
    (left (5*t+3) (mem_Icc.mpr (by omega)) (by omega)) (by constructor <;> omega)
  change S (i+1)-S i = 5*t-3 at a0
  change S (i+2)-S (i+1) = 5*t-2 at a1
  change S (i+3)-S (i+2) = 5*t-1 at a2
  change S (i+4)-S (i+3) = 5*t+1 at a3
  change S (i+5)-S (i+4) = 5*t+2 at a4
  change S (i+6)-S (i+5) = 5*t+3 at a5
  have first : S (i+6)-S i = 30*t := by omega
  obtain ⟨p,pm,b0⟩ := mem_image.mp (right (6*t-2) (mem_Icc.mpr (by omega)))
  have hp := mem_range.mp pm
  obtain ⟨p1,b1⟩ := repairedStep g hole hp b0
    (right (6*t-1) (mem_Icc.mpr (by omega))) (by constructor <;> omega)
  obtain ⟨p2,b2⟩ := repairedStep g hole p1 b1
    (right (6*t) (mem_Icc.mpr (by omega))) (by constructor <;> omega)
  obtain ⟨p3,b3⟩ := repairedStep g hole p2 b2
    (right (6*t+1) (mem_Icc.mpr (by omega))) (by constructor <;> omega)
  obtain ⟨p4,b4⟩ := repairedStep g hole p3 b3
    (right (6*t+2) (mem_Icc.mpr (by omega))) (by constructor <;> omega)
  change S (p+1)-S p = 6*t-2 at b0
  change S (p+2)-S (p+1) = 6*t-1 at b1
  change S (p+3)-S (p+2) = 6*t at b2
  change S (p+4)-S (p+3) = 6*t+1 at b3
  change S (p+5)-S (p+4) = 6*t+2 at b4
  have last : S (p+5)-S p = 30*t := by omega
  obtain ⟨z,hz,lo,up⟩ := gap
  obtain ⟨q,qm,eq⟩ := mem_image.mp hz
  have iq : i+5 < q := repairedOrder g (i:=i+5) i5 (by rw [a5,eq]; exact lo)
  have qp : q < p := repairedOrder g (mem_range.mp qm) (by rw [eq,b0]; exact up)
  exact ⟨p+5,p4,b4,i,i+6,p,by omega,by omega,by omega,first.trans last.symm⟩

#print axioms repaired_runs
end Credit357
