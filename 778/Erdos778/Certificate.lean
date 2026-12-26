import Erdos778.Relabel

/-! # Sufficient local rules for a strategy table
The table is represented by the set of positions it certifies with
Alice to move. Repeated positions can be covered up to a permutation. -/
namespace Erdos778
open Finset
variable {n : ℕ} {r b : Finset (Edge n)}

theorem after_red (r b : Finset (Edge n)) (x : Edge n) :
    remaining (insert x r) b = (remaining r b).erase x := by
  ext y
  simp only [remaining,mem_sdiff,mem_union,mem_insert,mem_erase]
  grind

theorem after_blue (r b : Finset (Edge n)) (x : Edge n) :
    remaining r (insert x b) = (remaining r b).erase x := by
  ext y
  simp only [remaining,mem_sdiff,mem_union,mem_insert,mem_erase]
  grind

theorem all_red (h : ∀ x ∈ remaining r b, Defend (insert x r) b true)
    (endgame : remaining r b = ∅ → score r ≤ score b) : Defend r b false := by
  unfold Defend
  generalize hs : (remaining r b).card = k
  cases k with
  | zero =>
    rw [Force,union_empty,union_empty]
    exact endgame (card_eq_zero.mp hs)
  | succ k =>
    rw [Force]
    intro x hx
    have g := h x hx
    unfold Defend at g
    rw [after_red,card_erase_of_mem hx,hs,Nat.add_sub_cancel] at g
    change Force k true ((remaining r b).erase x)
      (fun u v => score (r ∪ insert x v) ≤ score (b ∪ u))
    simpa only [insert_union,union_insert] using g

theorem one_blue {x : Edge n} (hx : x ∈ remaining r b)
    (h : Defend r (insert x b) false) : Defend r b true := by
  unfold Defend at *
  rw [after_blue] at h
  have hs : (remaining r b).card = ((remaining r b).erase x).card+1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr (show (remaining r b).Nonempty from ⟨x,hx⟩)
    omega
  rw [hs,Force]
  refine ⟨x,hx,?_⟩
  change Force ((remaining r b).erase x).card false ((remaining r b).erase x)
    (fun u v => score (r ∪ v) ≤ score (b ∪ insert x u))
  simpa only [insert_union,union_insert] using h

abbrev Table9 := Finset (Edge 9) → Finset (Edge 9) → Prop

def Small (r b : Finset (Edge 9)) : Prop :=
  r ∪ b ⊆ boardEdges 9 ∧ Disjoint r b ∧
  ∃ k, (k = 3 ∨ k ≤ score b) ∧
    potential 21 r (remaining r b) (cliqueTargets 9 (k+1)) < 2^21

def Responds (C : Table9) (r b : Finset (Edge 9)) : Prop :=
  Small r b ∨
    ∃ p : Equiv.Perm (Fin 9), ∃ y ∈ remaining (permute p r) (permute p b),
      C (permute p r) (insert y (permute p b))

structure Closed (C : Table9) : Prop where
  full : ∀ r b, C r b → remaining r b = ∅ → score r ≤ score b
  cover : ∀ r b, C r b → ∀ x ∈ remaining r b, Responds C (insert x r) b

theorem table_sound {C : Table9} (h : Closed C) {r b : Finset (Edge 9)} (hc : C r b) :
    Defend r b false := by
  generalize hs : (remaining r b).card = k
  induction k using Nat.strongRecOn generalizing r b with
  | ind k ih =>
    refine all_red ?_ (h.full r b hc)
    intro x hx
    rcases h.cover r b hc x hx with ⟨hl,hd,j,hj,hsum⟩ | ⟨p,y,hy,hnext⟩
    · apply (defend_iff _ _ _).mpr
      exact nine_leaf hl hd hj hsum
    · apply defend_perm p
      apply one_blue hy
      apply ih _ _ hnext rfl
      rw [after_blue,card_erase_of_mem hy,remaining_perm,
        card_image_of_injective _ (Sym2.map.injective p.injective),after_red,
        card_erase_of_mem hx,hs]
      have := card_pos.mpr (show (remaining r b).Nonempty from ⟨x,hx⟩)
      omega

/-- A closed table containing the empty board suffices for the K9 case. -/
theorem check_table {C : Table9} (h : Closed C) (start : C ∅ ∅) :
    ¬ AliceWinsClique 9 :=
  (defend_start 9).mp (table_sound h start)

end Erdos778

