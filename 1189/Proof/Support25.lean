import ZDefinitions
import Project25
import LiftSeven
import MoreGap

/-! # The second size with minimum 60
A support calculation above modulus 24. We measure the holes in each
parity, in addition to their total number. -/
namespace E1189.TwentyFive
open Finset Zones Seven FiveWays HighLow
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

variable {N : Finset ℕ} {a : ℕ → ℤ}

def actualGap (N : Finset ℕ) (a : ℕ → ℤ) :=
  GP (valAt N a 4) (valAt N a 6) (valAt N a 8) (valAt N a 12)

def spare (N : Finset ℕ) (a : ℕ → ℤ) :=
  oneClass 24 N a ∪ Rows E N a 2

def bonusRows (N : Finset ℕ) (a : ℕ → ℤ) :=
  if 120 ∈ N then ({res a 120 24} : Finset ℕ) else ∅

def window (a : ℕ → ℤ) (r e b : ℕ) :=
  zone25 e (res a 10 2) (res a 20 4) (res a 30 6) (res a 60 12) r b

theorem schedule (N : Finset ℕ) (a : ℕ → ℤ) : ∃ r ∈ range 15,
    (r < 12 → T ⊆ N) ∧
    (∀ x : ℕ, 3 ≤ (Active T N a 3 x).card → x%12 = r) ∧
    (∀ x : ℕ, 2 ≤ (Active T N a 3 x).card →
      if r < 12 then x%6 = r%6 else x%3 = r%3) := by
  by_cases h : ∃ y : ℕ, 3 ≤ (Active T N a 3 y).card
  · obtain ⟨y,hy⟩ := h
    have hlt := Nat.mod_lt y (by decide : 0 < 12)
    refine ⟨y%12,mem_range.mpr (by omega),?_,?_,?_⟩
    · intro _ d hd
      have ha : d ∈ Active T N a 3 y := by rw [allT hy]; assumption
      exact (mem_filter.mp ha).2.1
    · intro x hx
      exact rowEq (d:=36) (by rw [allT hx]; decide) (by rw [allT hy]; decide) (by decide)
    · intro x hx
      rw [if_pos hlt,Nat.mod_mod_of_dvd y (by decide : 6 ∣ 12)]
      exact same6 hx hy
  · by_cases hh : ∃ y : ℕ, 2 ≤ (Active T N a 3 y).card
    · obtain ⟨y,hy⟩ := hh
      refine ⟨12+y%3,mem_range.mpr (by omega),fun he => (by omega : False).elim,
        fun x hx => (h ⟨x,hx⟩).elim,?_⟩
      intro x hx
      rw [if_neg (by omega : ¬12+y%3 < 12),same3 hx hy]
      omega
    · exact ⟨12,by decide,fun h => (by omega : False).elim,fun x hx => (h ⟨x,hx⟩).elim,
        fun x hx => (hh ⟨x,hx⟩).elim⟩

theorem score25 (hn : Normal a) {e x b : ℕ} (he : e ∉ N) (hx : x < 24)
    (hb : x ∈ bonusRows N a → 1 ≤ b) :
    (Active K25 N a 5 x).card ≤ score e (res a 10 2) (res a 20 4) (res a 30 6) x +
      (if e ≠ 60 ∧ x%12 = res a 60 12 then 1 else 0) + b := by
  let P := fun d : ℕ => d ∈ N ∧ (x:ℤ) ≡ a d [ZMOD ((d/5:ℕ):ℤ)]
  have h1 := cardStep (P:=P) 60 F (Q:=e ≠ 60 ∧ x%12 = res a 60 12)
    (fun h => ⟨fun h60 => he (h60.symm ▸ h.1), res_of_hit h.2⟩)
  have h2 := cardStep (P:=P) 120 (insert 60 F) (Q:=120 ∈ N ∧ x%24 = res a 120 24)
    (fun h => ⟨h.1,res_of_hit h.2⟩)
  have h3 := scoreBound N a hn.1 hn.2 e he x
  have h4 : (if 120 ∈ N ∧ x%24 = res a 120 24 then 1 else 0) ≤ b := by
    split
    · rename_i h
      apply hb
      rw [bonusRows,if_pos h.1,mem_singleton]
      exact (Nat.mod_eq_of_lt (by omega : x < 24)).symm.trans h.2
    · exact Nat.zero_le _
  exact h2.trans (Nat.add_le_add (h1.trans (Nat.add_le_add h3 le_rfl)) h4)

/-- The columns supplied by 120 can affect only one base point.
When measuring the whole window we also allow one extra column
on every point as a safe upper estimate. -/
theorem windowCover (h : N ⊆ insert 120 A25) (hn : Normal a)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)])
    {r : ℕ} (pr : ∀ x : ℕ, 3 ≤ (Active T N a 3 x).card → x%12 = r)
    (pa : ∀ x : ℕ, 2 ≤ (Active T N a 3 x).card →
      if r < 12 then x%6 = r%6 else x%3 = r%3)
    (e : ℕ) (he : e ∉ N) (b : ℕ) (x : ℕ) (hx : x ∈ actualGap N a)
    (hs : x ∉ spare N a) (hb : x ∈ bonusRows N a → 1 ≤ b) :
    x ∈ window a r e b := by
  obtain ⟨hr,h4,h6,h8,h12⟩ := mem_filter.mp hx
  have hl := mem_range.mp hr
  have hg : ∀ d ∈ N, d ∈ B25 → x%d ≠ res a d d := by
    intro d hd hd'
    rw [← show valAt N a d = res a d d by rw [valAt,if_pos hd]]
    simp only [B25,mem_insert,mem_singleton] at hd'
    rcases hd' with rfl|rfl|rfl|rfl <;> assumption
  have h24 : x ≠ valAt N a 24 := fun hx => hs (mem_union_left _
    (mem_filter.mpr ⟨hr,(Nat.mod_eq_of_lt hl).trans hx⟩))
  have hE : x ∉ Rows E N a 2 := fun hx => hs (mem_union_right _ hx)
  have bound := score25 hn he hl hb
  apply mem_filter.mpr
  refine ⟨hr,?_⟩
  rcases grid25 h a ha x hr hg h24 hE with ht|hc|⟨h45,ht,hc⟩
  · exact Or.inl (pr x ht)
  · exact Or.inr (Or.inl (hc.trans bound))
  · exact Or.inr (Or.inr ⟨fun h => he (h.symm ▸ h45),pa x ht,hc.trans bound⟩)

theorem spareBound (N : Finset ℕ) (a : ℕ → ℤ) :
    (spare N a).card ≤ (if 24 ∈ N then 1 else 0) + (if E ⊆ N then 1 else 0) :=
  (card_union_le _ _).trans (Nat.add_le_add (simple _ _ _ _ (by decide +kernel)) (eBound _ _))

theorem bonusBound (N : Finset ℕ) (a : ℕ → ℤ) :
    (bonusRows N a).card ≤ if 120 ∈ N then 1 else 0 := by
  unfold bonusRows
  split <;> simp

theorem countThree {W X Y Z : Finset ℕ} (h : W ⊆ X ∪ Y ∪ Z) :
    W.card ≤ X.card + Y.card + Z.card :=
  (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))

end E1189.TwentyFive
