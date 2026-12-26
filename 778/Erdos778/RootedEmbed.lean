import Erdos778.Rooted
import Erdos778.Jump

/-! # Restricting the rooted blocking game to a smaller board -/

namespace Erdos778.Rooted
open Finset

section Delete

variable {E : Type} [DecidableEq E] {P : Finset E → Prop}
variable {turn : Bool} {S T : Finset E}

/-- A free cell can be removed without hurting a blocker whose
objective depends only on the opponent's final cells. If the proposed
opening is the deleted cell, the blocker steals the resulting
second-player strategy. -/
private theorem remove_one (hp : Favorable (fun _ b => P b)) {x : E} (hx : x ∉ S)
    (h : Force (insert x S).card turn (insert x S) (fun _ b => P b)) :
    Force S.card turn S (fun _ b => P b) := by
  rw [card_insert_of_notMem hx] at h
  cases turn with
  | false => exact reserve rfl hx hp h
  | true =>
    rw [Force] at h
    obtain ⟨y,hy,w⟩ := h
    rcases mem_insert.mp hy with rfl | hy
    · rw [erase_insert hx] at w
      exact steal rfl hp w
    have hne : x ≠ y := fun e => hx (e.symm ▸ hy)
    rw [erase_insert_of_ne hne] at w
    have hs : S.card = (S.erase y).card + 1 := by
      rw [card_erase_of_mem hy]
      have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
      omega
    rw [hs] at w
    rw [hs,Force]
    have out := reserve (x := x) (S := S.erase y) rfl (by simp [hx]) hp w
    exact ⟨y,hy,out⟩

private theorem remove_cells (hp : Favorable (fun _ b => P b)) (sub : S ⊆ T)
    (h : Force T.card turn T (fun _ b => P b)) :
    Force S.card turn S (fun _ b => P b) := by
  have aux (U : Finset E) :
      Force (S ∪ U).card turn (S ∪ U) (fun _ b => P b) →
        Force S.card turn S (fun _ b => P b) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U _ ih =>
      rw [union_insert]
      intro w
      apply ih
      by_cases hx : x ∈ S ∪ U
      · rwa [insert_eq_of_mem hx] at w
      exact remove_one hp hx w
  apply aux T
  rw [union_eq_right.mpr sub]
  exact h

end Delete

variable {n m : ℕ} {y : Fin n} {z : Fin m}

private theorem no_root_favorable (z : Fin m) :
    Favorable (fun _ r => ¬ HasRoot z r) := by
  intro _ _ _ _ _ sub h
  rintro ⟨U,hz,hk,hU⟩
  exact h ⟨U,hz,hk,hU.trans sub⟩

theorem HasRoot.map {a : Finset (Edge n)} (h : HasRoot y a) {f : Fin n → Fin m}
    (hf : Function.Injective f) (hz : f y = z) :
    HasRoot z (a.image (Sym2.map f)) := by
  obtain ⟨U,hy,hk,hsub⟩ := h
  refine ⟨U.image f,?_,by rwa [card_image_of_injective _ hf],?_⟩
  · rw [←hz]
    exact mem_image_of_mem _ hy
  intro e he
  obtain ⟨⟨v,w⟩,hv,rfl⟩ := mem_image.mp he
  obtain ⟨hv',hw',hne⟩ := mem_offDiag.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv'
  obtain ⟨k,hk',rfl⟩ := mem_image.mp hw'
  have hik : i ≠ k := fun he => hne (congrArg f he)
  have mem : s(i,k) ∈ a :=
    hsub (mem_image.mpr ⟨(i,k),mem_offDiag.mpr ⟨hi,hk',hik⟩,rfl⟩)
  exact mem_image.mpr ⟨s(i,k),mem,Sym2.map_mk _ _ _⟩

/-- The rooted blocking strategy descends along any vertex injection
sending the small root to the large one. This preserves whose turn it is. -/
theorem restrict (hn : n ≤ m) {turn : Bool}
    (hb : Force (boardEdges m).card turn (boardEdges m) (fun _ red => ¬ HasRoot z red)) :
    Force (boardEdges n).card turn (boardEdges n) (fun _ red => ¬ HasRoot y red) := by
  let g : Fin n → Fin m := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hn⟩
  have hg : Function.Injective g := fun i j he => Fin.ext (congrArg (fun a : Fin m => a.val) he)
  let f := (⇑(Equiv.swap (g y) z)) ∘ g
  have hf : Function.Injective f := (Equiv.swap _ _).injective.comp hg
  have hz : f y = z := Equiv.swap_apply_left _ _
  have sub : (boardEdges n).image (Sym2.map f) ⊆ boardEdges m := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    revert hd
    refine Sym2.inductionOn d (fun v w => ?_)
    rw [Sym2.map_mk,Jump.mem_board,Jump.mem_board]
    exact hf.ne
  have h := remove_cells (no_root_favorable z) sub hb
  have hm : Force ((boardEdges n).image (Sym2.map f) ∪ ∅).card turn
      ((boardEdges n).image (Sym2.map f) ∪ ∅) (fun _ red => ¬ HasRoot z red) := by
    simpa using h
  by_contra bad
  obtain ⟨a,b,A,B,_,ha,hb'⟩ := Jump.interleave (Sym2.map.injective hf)
    (by simp) (show Jump.Paired id (∅ : Finset (Edge m)) by simp [Jump.Paired])
    (no_root_favorable z) hm (dual.mp bad)
  apply hb'
  intro hroot
  obtain ⟨U,hu,hk,hc⟩ := hroot.map hf hz
  exact ha ⟨U,hu,hk,hc.trans subset_union_left⟩

end Erdos778.Rooted
