import Erdos778.Test

namespace Erdos778
open Finset
variable {E : Type} [DecidableEq E]

/-- A win negated is an opponent's win with the complementary payoff. -/
theorem dual {k : ℕ} {t : Bool} {S : Finset E} {P : Goal E} :
    ¬Force k t S P ↔ Force k (!t) S (fun b a => ¬P a b) := by
  induction k generalizing S t P with
  | zero => rfl
  | succ k ih =>
    cases t with
    | true =>
      rw [Force, Bool.not_true, Force]
      simp only [not_exists, not_and]
      exact forall_congr' fun x => forall_congr' fun _ => ih
    | false =>
      rw [Force, Bool.not_false, Force]
      constructor
      · intro h
        obtain ⟨x,hx⟩ := not_forall.mp h
        by_cases hm : x ∈ S
        · exact ⟨x,hm,ih.mp (fun hh => hx (fun _ => hh))⟩
        · exact False.elim (hx (fun g => False.elim (hm g)))
      · rintro ⟨x,hx,g⟩ h
        exact (ih (t := true) (P := takeR P x) (S := S.erase x)).mpr g (h x hx)

/-- Strengthen a terminal predicate using the board's partition invariant. -/
theorem adapt {k : ℕ} {t : Bool} {S : Finset E} {P Q : Goal E}
    (sz : S.card = k)
    (step : ∀ a b, a ∪ b = S → Disjoint a b → P a b → Q a b)
    (h : Force k t S P) : Force k t S Q := by
  induction k generalizing S t P Q with
  | zero => exact step ∅ ∅ (by simp [card_eq_zero.mp sz]) (by simp) h
  | succ k ih =>
    have aux (x : E) (hx : x ∈ S) (a b : Finset E) (hu : a ∪ b = S.erase x) :
        x ∉ a ∧ x ∉ b ∧ insert x (a ∪ b) = S := by
      have he := notMem_erase x S
      rw [← hu] at he
      simp only [mem_union,not_or] at he
      exact ⟨he.1,he.2,by rw [hu,insert_erase hx]⟩
    cases t with
    | true =>
      rw [Force] at h
      rw [Force]
      obtain ⟨x,hx,g⟩ := h
      refine ⟨x,hx,ih (by rw [card_erase_of_mem hx,sz]; omega) ?_ g⟩
      intro a b hu hd
      obtain ⟨_,hb,he⟩ := aux x hx a b hu
      exact step (insert x a) b (by rw [insert_union,he]) (disjoint_insert_left.mpr ⟨hb,hd⟩)
    | false =>
      rw [Force] at h
      rw [Force]
      intro x hx
      refine ih (by rw [card_erase_of_mem hx,sz]; omega) ?_ (h x hx)
      intro a b hu hd
      obtain ⟨ha,_,he⟩ := aux x hx a b hu
      exact step a (insert x b) (by rw [union_comm,insert_union,union_comm b a,he])
        (disjoint_insert_right.mpr ⟨ha,hd⟩)

/-- Against a second player with increasing payoff P, the starting player
can force the implication that P for the other side entails P for them too. -/
theorem match_second {P : Goal E} (hp : Favorable P) (S : Finset E) :
    Force S.card true S (fun b a => P a b → P b a) := by
  by_cases h : Force S.card false S P
  · exact adapt rfl (fun _ _ _ _ hb _ => hb) (steal rfl hp h)
  · exact adapt rfl (fun _ _ _ _ hbad ha => False.elim (hbad ha)) (dual.mp h)

end Erdos778

