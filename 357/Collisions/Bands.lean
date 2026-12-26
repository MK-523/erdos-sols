import CollisionCount

namespace Credit357
open Finset
set_option maxHeartbeats 1800000

def values (S : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (range m).image (fun i => S (i+1) - S i)

def holes (S : ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  Icc (n/2+1) (2*n/3) \ values S m

def complete (S : ℕ → ℕ) (m _n t : ℕ) : Prop :=
  (∀ z ∈ Icc (5*t) (5*t+5), z ∈ values S m) ∧
  (∀ z ∈ Icc (6*t+1) (6*t+5), z ∈ values S m)

instance completeDecidable (S : ℕ → ℕ) (m n t : ℕ) :
    Decidable (complete S m n t) := by
  unfold complete
  infer_instance

def wins (S : ℕ → ℕ) (m n : ℕ) : Finset ℕ :=
  (Icc (n/10+1) (n/9-1)).filter (complete S m n)

variable {S : ℕ → ℕ} {m n t : ℕ}

lemma mem_wins : t ∈ wins S m n ↔
    (n/10+1 ≤ t ∧ t ≤ n/9-1) ∧ complete S m n t := by
  rw [wins,mem_filter,mem_Icc]

/-- All missing integers of a lower window are at or below 5n/9.
Upper windows lie strictly above this boundary. The lower windows share
one endpoint, so one additional preimage per hole suffices. -/
private def primary (n z : ℕ) := if 9*z ≤ 5*n then z/5 else z/6

private lemma covered (large : 300 ≤ n) :
    Icc (n/10+1) (n/9-1) ⊆
    (wins S m n ∪ (holes S m n).image (primary n)) ∪
      (holes S m n).image (fun z => (z-1)/5) := by
  intro t ht
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  rw [mem_union,mem_union]
  by_cases hsec : t ∈ (holes S m n).image (fun z => (z-1)/5)
  · exact Or.inr hsec
  by_cases hpri : t ∈ (holes S m n).image (primary n)
  · exact Or.inl (Or.inr hpri)
  refine Or.inl (Or.inl (mem_wins.mpr ⟨⟨lo,hi⟩,?_,?_⟩))
  · intro z hz
    obtain ⟨zl,zr⟩ := mem_Icc.mp hz
    by_contra miss
    have h : z ∈ holes S m n :=
      mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩
    by_cases eq : z = 5*t+5
    · exact hsec (mem_image.mpr ⟨z,h,by omega⟩)
    · apply hpri
      refine mem_image.mpr ⟨z,h,?_⟩
      rw [primary, if_pos (by omega)]
      omega
  · intro z hz
    obtain ⟨zl,zr⟩ := mem_Icc.mp hz
    by_contra miss
    have h : z ∈ holes S m n :=
      mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩
    apply hpri
    refine mem_image.mpr ⟨z,h,?_⟩
    rw [primary, if_neg (by omega)]
    omega

/-- The disjoint upper windows and the shared lower boundaries give a
one-stage estimate. The proof does not use strict increase of the terms. -/
theorem band_count_tight (large : 300 ≤ n) :
    n ≤ 90*(2*(holes S m n).card+(wins S m n).card)+170 := by
  have bound : (Icc (n/10+1) (n/9-1)).card ≤
      (wins S m n).card + (holes S m n).card + (holes S m n).card :=
    (card_le_card (covered (S:=S) (m:=m) large)).trans
      ((card_union_le _ _).trans <| Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le)
  rw [Nat.card_Icc] at bound
  omega

theorem band_count (large : 300 ≤ n) :
    n ≤ 180*((holes S m n).card+(wins S m n).card)+360 := by
  have := band_count_tight (S:=S) (m:=m) large
  omega

#print axioms band_count_tight
#print axioms band_count
end Credit357
