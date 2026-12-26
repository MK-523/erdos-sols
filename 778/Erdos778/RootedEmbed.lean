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

/-- A blocker can ignore any set of cells omitted by a smaller board. -/
theorem remove_cells (hp : Favorable (fun _ b => P b)) (sub : S ⊆ T)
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

theorem image_board {f : Fin n → Fin m} (hf : Function.Injective f) :
    (boardEdges n).image (Sym2.map f) ⊆ boardEdges m := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  revert hd
  refine Sym2.inductionOn d (fun v w => ?_)
  rw [Sym2.map_mk,Jump.mem_board,Jump.mem_board]
  exact hf.ne

private theorem restrict_to {f : Fin n → Fin m} (hf : Function.Injective f) (hz : f y = z)
    {T : Finset (Edge m)} (sub : (boardEdges n).image (Sym2.map f) ⊆ T) {turn : Bool}
    (hb : Force T.card turn T (fun _ red => ¬ HasRoot z red)) :
    Force (boardEdges n).card turn (boardEdges n) (fun _ red => ¬ HasRoot y red) := by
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
  exact restrict_to hf hz (image_board hf) hb

/-- Embed the small board away from one specified non-root vertex. -/
private theorem avoid_vertex (hn : n + 1 ≤ m) (y : Fin n) {w : Fin m} (hw : z ≠ w) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ f y = z ∧ ∀ i, f i ≠ w := by
  let last : Fin m := ⟨n,hn⟩
  let g : Fin n → Fin m := fun i => ⟨i.val,lt_trans i.isLt hn⟩
  have hg : Function.Injective g := fun i j he => Fin.ext (congrArg (fun a : Fin m => a.val) he)
  let p := Equiv.swap last w
  have omitW (i : Fin n) : p (g i) ≠ w := by
    intro he
    have hl : p last = w := Equiv.swap_apply_left _ _
    have he' : g i = last := p.injective (he.trans hl.symm)
    have eq : i.val = n := congrArg (fun a : Fin m => a.val) he'
    exact Nat.ne_of_lt i.isLt eq
  let q := Equiv.swap (p (g y)) z
  have fixed : q w = w := Equiv.swap_apply_of_ne_of_ne (omitW y).symm hw.symm
  refine ⟨fun i => q (p (g i)),q.injective.comp (p.injective.comp hg),
    Equiv.swap_apply_left _ _,?_⟩
  intro i hi
  exact omitW i (q.injective (hi.trans fixed.symm))

/-- A first-player blocker on m vertices gives a second-player blocker
on any strictly smaller board. Omit a non-root endpoint of the opening
edge, so that no edge of the chosen copy has been played yet. -/
theorem restrict_first (hn : n + 1 ≤ m)
    (hb : Force (boardEdges m).card true (boardEdges m) (fun _ red => ¬ HasRoot z red)) :
    Force (boardEdges n).card false (boardEdges n) (fun _ red => ¬ HasRoot y red) := by
  have hm : 2 ≤ m := by have := y.isLt; omega
  generalize hs : (boardEdges m).card = k at hb
  cases k with
  | zero =>
    let v : Fin m := ⟨0,by omega⟩
    let w : Fin m := ⟨1,hm⟩
    have he : s(v,w) ∈ boardEdges m := Jump.mem_board.mpr (by
      intro eq
      have : (0 : ℕ) = 1 := congrArg (fun i : Fin m => i.val) eq
      contradiction)
    rw [card_eq_zero.mp hs] at he
    exact False.elim (notMem_empty _ he)
  | succ k =>
    rw [Force] at hb
    obtain ⟨e,he,hb⟩ := hb
    have size : ((boardEdges m).erase e).card = k := by
      rw [card_erase_of_mem he,hs,Nat.add_sub_cancel]
    rw [← size] at hb
    revert he hb
    refine Sym2.inductionOn e (fun u v => ?_)
    intro he hb
    have ne := Jump.mem_board.mp he
    have choice : ∃ w : Fin m, z ≠ w ∧ (w = u ∨ w = v) := by
      by_cases hz : z = u
      · exact ⟨v,by rw [hz]; exact ne,Or.inr rfl⟩
      exact ⟨u,hz,Or.inl rfl⟩
    obtain ⟨w,hw,hw'⟩ := choice
    obtain ⟨f,hf,hz,ho⟩ := avoid_vertex hn y hw
    refine restrict_to hf hz (T := (boardEdges m).erase s(u,v)) ?_ hb
    intro d hd
    refine mem_erase.mpr ⟨?_,image_board hf hd⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    refine Sym2.inductionOn x (fun i j => ?_)
    rw [Sym2.map_mk,Ne,Sym2.eq_iff]
    have hi := ho i
    have hj := ho j
    grind

end Erdos778.Rooted
