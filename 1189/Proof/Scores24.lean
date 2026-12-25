import Fibres

/-! A row is a residue modulo 24. A class of modulus 60 can help in
at most two rows. The exceptional column from modulus 45 can help
only if the two classes modulo 9 and 18 are both present there. -/

namespace E1189.TwentyFour
open Finset Zones Seven FiveWays
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

def Core : Finset ℕ := {3,4,8}
def Start := Core ∪ {12,24}
def Twin : Finset ℕ := {9,18}
def Cols : Finset ℕ := insert 60 F
def Mixed := Start ∪ E ∪ Twin ∪ Cols ∪ {45}
def All24 := Mixed ∪ Z

def gaps (i j k : ℕ) :=
  (range 24).filter fun x => x%3 ≠ i ∧ x%4 ≠ j ∧ x%8 ≠ k

theorem gapCheck : ∀ i ∈ range 4, ∀ j ∈ range 5, ∀ k ∈ range 9,
    (gaps i j k).card ≤ 10 → (gaps i j k).card = 10 ∧ i < 3 ∧ j < 4 ∧ k < 8 := by
  decide +kernel

def points (e u v w s x : ℕ) :=
  score e u v w x + if x%6 = s then 1 else 0

def base (e u v w s : ℕ) :=
  (range 24).filter fun x => 5 ≤ points e u v w s x

def zone (e u v w s r : ℕ) :=
  (range 24).filter fun x => 5 ≤ points e u v w s x + if x%12 = r then 1 else 0

def bound (e s : ℕ) := if e = 0 ∧ s < 6 then 5 else 4

/-- We only need to inspect the residue of 60 when adding two to
the old bound would be too generous. The sentinel s=6 denotes an
unavailable exceptional column. -/
theorem scoreCheck : ∀ e ∈ insert 0 F, ∀ u ∈ range 2, ∀ v ∈ range 4, ∀ w ∈ range 6,
    ∀ s ∈ range 7, (base e u v w s).card ≤ 4 ∧
      ((base e u v w s).card + 2 ≤ bound e s ∨
        ∀ r ∈ range 12, (zone e u v w s r).card ≤ bound e s) := by
  decide +kernel

theorem scoreCap {e u v w s r : ℕ} (he : e ∈ insert 0 F) (hu : u ∈ range 2)
    (hv : v ∈ range 4) (hw : w ∈ range 6) (hs : s ∈ range 7) (hr : r ∈ range 12) :
    (zone e u v w s r).card ≤ bound e s := by
  rcases (scoreCheck e he u hu v hv w hw s hs).2 with h|h
  · let D := (range 24).filter fun x => x%12 = r
    have hd : D.card ≤ 2 := (by decide +kernel :
      ∀ t ∈ range 12, ((range 24).filter fun x => x%12 = t).card ≤ 2) r hr
    have sub : zone e u v w s r ⊆ base e u v w s ∪ D := by
      intro x hx
      obtain ⟨hrx,hx⟩ := mem_filter.mp hx
      split at hx
      · rename_i eq
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨hrx,eq⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hrx,hx⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add_left hd _).trans h))
  · exact h r hr

end E1189.TwentyFour
