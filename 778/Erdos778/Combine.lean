import Erdos778.Game

/-! # Combine strategies on disjoint boards -/
namespace Erdos778
open Finset
variable {E : Type} [DecidableEq E]

private def joint (A B : Finset E) (P Q : Goal E) : Goal E :=
  fun a b => P (a ∩ A) (b ∩ A) ∧ Q (a ∩ B) (b ∩ B)

private theorem joint_swap (A B : Finset E) (P Q : Goal E) :
    joint A B P Q = joint B A Q P := by
  funext a b
  exact propext and_comm

private theorem joint_step {A B : Finset E} {P Q : Goal E} {x : E}
    (hd : Disjoint A B) (hx : x ∈ A) :
    takeL (joint A B P Q) x = joint A B (takeL P x) Q ∧
    takeR (joint A B P Q) x = joint A B (takeR P x) Q := by
  have hn := disjoint_left.mp hd hx
  have l (s : Finset E) : insert x s ∩ A = insert x (s ∩ A) := by
    ext z
    simp only [mem_inter,mem_insert]
    grind
  have r (s : Finset E) : insert x s ∩ B = s ∩ B := by
    ext z
    simp only [mem_inter,mem_insert]
    grind
  constructor <;> funext a b <;> simp only [takeL,takeR,joint,l,r]

private theorem joint_erase {A B S T : Finset E} {x : E} (hd : Disjoint A B)
    (sa : S ⊆ A) (tb : T ⊆ B) (hx : x ∈ S) :
    (S ∪ T).erase x = S.erase x ∪ T := by
  have hn : x ∉ T := fun ht => disjoint_left.mp hd (sa hx) (tb ht)
  ext z
  simp only [mem_erase,mem_union]
  grind

private theorem joint_force {k : ℕ} {A B S T : Finset E} {P Q : Goal E} {t : Bool}
    (sz : (S ∪ T).card = k) (hd : Disjoint A B) (sa : S ⊆ A) (tb : T ⊆ B)
    (hp : Favorable P) (hq : Favorable Q)
    (p : Force S.card t S P) (q : Force T.card false T Q) :
    Force k t (S ∪ T) (joint A B P Q) := by
  induction k generalizing A B S T P Q t with
  | zero =>
    have he := card_eq_zero.mp sz
    rw [union_eq_empty] at he
    obtain ⟨rfl,rfl⟩ := he
    change joint A B P Q ∅ ∅
    simpa only [joint,empty_inter] using (show P ∅ ∅ ∧ Q ∅ ∅ from ⟨p,q⟩)
  | succ k ih =>
    have play {C D U V : Finset E} {R W : Goal E}
        (size : (U ∪ V).card = k+1) (dis : Disjoint C D) (uc : U ⊆ C) (vd : V ⊆ D)
        (hr : Favorable R) (hw : Favorable W)
        (g : Force U.card true U R) (h : Force V.card false V W) (ne : U.Nonempty) :
        Force (k+1) true (U ∪ V) (joint C D R W) := by
      generalize hu : U.card = l at g
      cases l with
      | zero => exact False.elim (ne.ne_empty (card_eq_zero.mp hu))
      | succ l =>
        rw [Force] at g
        obtain ⟨x,hx,move⟩ := g
        have member : x ∈ U ∪ V := mem_union.mpr (Or.inl hx)
        have step := joint_erase dis uc vd hx
        have hs : (U.erase x).card = l := by rw [card_erase_of_mem hx,hu,Nat.add_sub_cancel]
        rw [← hs] at move
        rw [Force]
        refine ⟨x,member,?_⟩
        rw [step,(joint_step (P := R) (Q := W) dis (uc hx)).1]
        exact ih (S := U.erase x) (T := V) (t := false)
          (by rw [←step,card_erase_of_mem member,size,Nat.add_sub_cancel])
          dis ((erase_subset x U).trans uc) vd (hr.left x) hw move h
    have reply {C D U V : Finset E} {R W : Goal E}
        (size : (U ∪ V).card = k+1) (dis : Disjoint C D) (uc : U ⊆ C) (vd : V ⊆ D)
        (hr : Favorable R) (hw : Favorable W)
        (g : Force U.card false U R) (h : Force V.card false V W) {x : E} (hx : x ∈ U) :
        Force k true ((U ∪ V).erase x) (takeR (joint C D R W) x) := by
      have member : x ∈ U ∪ V := mem_union.mpr (Or.inl hx)
      have step := joint_erase dis uc vd hx
      have hs : U.card = (U.erase x).card + 1 := by
        rw [card_erase_of_mem hx]
        have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
        omega
      rw [hs,Force] at g
      rw [step,(joint_step (P := R) (Q := W) dis (uc hx)).2]
      exact ih (S := U.erase x) (T := V) (t := true)
        (by rw [←step,card_erase_of_mem member,size,Nat.add_sub_cancel])
        dis ((erase_subset x U).trans uc) vd (hr.right x) hw (g x hx) h
    cases t with
    | false =>
      rw [Force]
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact reply sz hd sa tb hp hq p q hx
      rw [union_comm S T,joint_swap A B]
      exact reply (by rw [union_comm]; exact sz) hd.symm tb sa hq hp q p hx
    | true =>
      by_cases ne : S.Nonempty
      · exact play sz hd sa tb hp hq p q ne
      rw [not_nonempty_iff_eq_empty] at ne
      subst S
      have nt : T.Nonempty := card_pos.mp (by rw [empty_union] at sz; omega)
      have p' : Force (∅ : Finset E).card false ∅ P := p
      rw [union_comm (∅ : Finset E) T,joint_swap A B]
      exact play (by rw [union_comm]; exact sz) hd.symm tb sa hq hp
        (steal rfl hq q) p' nt

/-- Play the second-player strategy on T alongside the strategy on S.
If S ends on our turn, steal the second-player guarantee on T. -/
theorem combine {S T : Finset E} {P Q : Goal E} {t : Bool}
    (p : Force S.card t S P) (q : Force T.card false T Q)
    (hd : Disjoint S T) (hp : Favorable P) (hq : Favorable Q) :
    Force (S ∪ T).card t (S ∪ T)
      (fun a b => P (a ∩ S) (b ∩ S) ∧ Q (a ∩ T) (b ∩ T)) :=
  joint_force rfl hd (fun _ h => h) (fun _ h => h) hp hq p q

end Erdos778
