import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! # One-cell games on a finite board
Currying the payoff lets each induction step remove one free cell.
The player whose payoff is being evaluated chooses on true turns. -/
namespace Erdos778
open Finset
variable {E : Type} [DecidableEq E]
abbrev Goal (E : Type) := Finset E → Finset E → Prop

def takeL (P : Goal E) (x : E) : Goal E := fun a b => P (insert x a) b
def takeR (P : Goal E) (x : E) : Goal E := fun a b => P a (insert x b)

def Force : ℕ → Bool → Finset E → Goal E → Prop
  | 0, _, _, P => P ∅ ∅
  | k+1, true, S, P => ∃ x ∈ S, Force k false (S.erase x) (takeL P x)
  | k+1, false, S, P => ∀ x ∈ S, Force k true (S.erase x) (takeR P x)

def Favorable (P : Goal E) : Prop :=
  ∀ ⦃a b c d⦄, a ⊆ c → d ⊆ b → P a b → P c d

theorem Favorable.left {P : Goal E} (h : Favorable P) (x : E) : Favorable (takeL P x) :=
  fun _ _ _ _ hac hdb => h (insert_subset_insert x hac) hdb
theorem Favorable.right {P : Goal E} (h : Favorable P) (x : E) : Favorable (takeR P x) :=
  fun _ _ _ _ hac hdb => h hac (insert_subset_insert x hdb)

/-- If the second player could win with x still free, they can still win
as second with x already theirs and omitted from the board. -/
theorem reserve {k : ℕ} {S : Finset E} {x : E} {P : Goal E}
    (sz : S.card = k) (hx : x ∉ S) (hp : Favorable P)
    (h : Force (k+1) false (insert x S) P) :
    Force k false S (takeL P x) := by
  induction k using Nat.strongRecOn generalizing S x P with
  | ind k ih =>
    cases k with
    | zero =>
      rw [Force] at h
      have hw := h x (mem_insert_self ..)
      change P (insert x ∅) ∅
      exact hp (empty_subset _) (empty_subset _) (show P ∅ (insert x ∅) from hw)
    | succ k =>
      rw [Force]
      intro y hy
      have ne : x ≠ y := by rintro rfl; contradiction
      rw [Force] at h
      have h1 := h y (mem_insert_of_mem hy)
      rw [erase_insert_of_ne ne, Force] at h1
      obtain ⟨z,hz,hw⟩ := h1
      have hsz : (S.erase y).card = k := by rw [card_erase_of_mem hy,sz]; omega
      have hxy : x ∉ S.erase y := by simp [hx]
      cases k with
      | zero =>
        have he := card_eq_zero.mp hsz
        simp [he] at hz
        subst z
        exact hw
      | succ j =>
        rw [Force]
        rcases mem_insert.mp hz with hzx | hz'
        · subst z
          obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < (S.erase y).card by omega)
          refine ⟨w,hw',?_⟩
          rw [erase_insert hxy] at hw
          have hh := ih j (by omega) (S := (S.erase y).erase w) (x := w)
            (by rw [card_erase_of_mem hw',hsz];omega) (by simp)
            ((hp.right y).left x)
          rw [insert_erase hw'] at hh
          exact hh hw
        · have nxz : x ≠ z := by rintro rfl; contradiction
          refine ⟨z,hz',?_⟩
          rw [erase_insert_of_ne nxz] at hw
          have hh := ih j (by omega) (S := (S.erase y).erase z) (x := x)
            (by rw [card_erase_of_mem hz',hsz];omega) (by simp [hxy])
            ((hp.right y).left z) hw
          have he : takeL (takeR (takeL P x) y) z = takeL (takeL (takeR P y) z) x := by
            funext a b
            simp only [takeL, takeR, insert_comm x z]
          rw [he]
          exact hh

/-- The first player can inherit a second-player guarantee. -/
theorem steal {k : ℕ} {S : Finset E} {P : Goal E} (sz : S.card = k)
    (hp : Favorable P) (h : Force k false S P) :
    Force k true S P := by
  cases k with
  | zero => exact h
  | succ k =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    rw [Force]
    refine ⟨x,hx,reserve (by rw [card_erase_of_mem hx,sz]; omega) (by simp) hp ?_⟩
    rw [insert_erase hx]
    exact h

/-- Compatible guarantees give a partition at which both hold. -/
theorem meet {k : ℕ} {S : Finset E} {P Q : Goal E} (sz : S.card = k)
    (h : Force k true S P) (g : Force k false S Q) :
    ∃ a b, a ∪ b = S ∧ Disjoint a b ∧ b.card ≤ a.card ∧ a.card ≤ b.card+1 ∧ P a b ∧ Q b a := by
  induction k generalizing S P Q with
  | zero =>
    exact ⟨∅,∅,by simp [card_eq_zero.mp sz], by simp, le_rfl, by simp, h,g⟩
  | succ k ih =>
    rw [Force] at h
    rw [Force] at g
    obtain ⟨x,hx,hh⟩ := h
    obtain ⟨b,a,e,d,s,t,hb,ha⟩ :=
      ih (S := S.erase x) (by rw [card_erase_of_mem hx,sz]; omega) (g x hx) hh
    have he := notMem_erase x S
    rw [← e] at he
    simp only [mem_union,not_or] at he
    refine ⟨insert x a,b,?_,?_,?_,?_,ha,hb⟩
    · rw [insert_union, union_comm a b, e, insert_erase hx]
    · exact disjoint_insert_left.mpr ⟨he.1,d.symm⟩
    · rw [card_insert_of_notMem he.2]; omega
    · rw [card_insert_of_notMem he.2]; omega

end Erdos778

