import Erdos778.Replay

/-! # Blocking all four-cliques at a designated vertex

Rows list the blocker's claimed set and a subset of the board sufficient
for the remaining strategy. Extra moves by the builder are harmless. We
can simulate an arbitrary listed attack instead, keeping the extra cell
free in the real game. Each round still consumes two actual cells. -/
namespace Erdos778.RootBlock
open Finset Replay

def root : Fin 11 := 10
def Hits (r : Edges 11) : Prop :=
  ∀ U : Finset (Fin 11), root ∈ U → U.card = 4 → ¬Disjoint (cliqueEdges U) r

def Win (r T : Edges 11) : Prop :=
  Force T.card false T (fun a _ => Hits (r ∪ a))

theorem pull_hits (p : Equiv.Perm (Fin 11)) (hp : p root = root) {r : Edges 11}
    (h : Hits (permute p r)) : Hits r := by
  intro U hu hc hd
  apply h (U.image p) (by rw [←hp]; exact mem_image_of_mem p hu) (by rw [card_image_of_injective _ p.injective,hc])
  apply disjoint_left.mpr
  intro e he hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp he
  obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have ee : s(i,j) = x := Sym2.map.injective p.injective eq
  exact disjoint_left.mp hd (mem_image.mpr
    ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,fun hij => hn (congrArg p hij)⟩,ee⟩) hx

theorem pull_win (p : Equiv.Perm (Fin 11)) (hp : p root = root) {r T : Edges 11}
    (h : Win (permute p r) (permute p T)) : Win r T := by
  unfold Win at *
  rw [permute,card_image_of_injective _ (Sym2.map.injective p.injective)] at h
  refine pull _ (Sym2.map.injective p.injective) ?_ h
  intro a b g
  apply pull_hits p hp
  simpa only [permute,image_union] using g

theorem done {r : Edges 11} (h : Hits r) (T : Edges 11) : Win r T := by
  refine adapt rfl ?_ (force_avoidsPairs id rfl)
  intro a b _ _ _ U hu hc hd
  exact h U hu hc (hd.mono_right subset_union_left)

theorem round {r T : Edges 11} (hn : T.Nonempty)
    (h : ∀ x ∈ T, ∃ y ∈ T.erase x, Win (insert y r) ((T.erase x).erase y)) :
    Win r T := by
  unfold Win
  generalize he : T.card = k
  cases k with
  | zero => exact False.elim ((card_pos.mpr hn).ne' he)
  | succ k =>
    rw [Force]
    intro x hx
    obtain ⟨y,hy,hw⟩ := h x hx
    have hg : (T.erase x).card = k := by rw [card_erase_of_mem hx,he,Nat.add_sub_cancel]
    cases k with
    | zero => exact False.elim ((card_pos.mpr (show (T.erase x).Nonempty from ⟨y,hy⟩)).ne' hg)
    | succ k =>
      rw [Force]
      refine ⟨y,hy,?_⟩
      unfold Win at hw
      rw [card_erase_of_mem hy,hg,Nat.add_sub_cancel] at hw
      change Force k false _ (fun a _ => Hits (r ∪ insert y a))
      simpa only [insert_union,union_insert] using hw

def valid (t : Rows 11) (a : Row 11) (m : Move 11) : Bool :=
  decide (m.p root = root ∧ m.i < t.size ∧ m.y ∈ a.blue.erase m.x ∧
    (child t m).red = permute m.p (insert m.y a.red) ∧
    (child t m).blue ⊆ permute m.p ((a.blue.erase m.x).erase m.y))

def targets := (chooseVertices 11 4 (List.finRange 11)).filter (fun U => root ∈ U)
def testRow (t : Rows 11) (a : Row 11) : Bool :=
  if a.leaf then targets.all (fun U => decide (¬Disjoint (cliqueEdges U) a.red))
  else
    let ms : List (Move 11) := moves a.data
    decide (a.blue.Nonempty ∧ a.blue ⊆ (ms.map Move.x).toFinset) &&
      ms.all (valid t a)

def first : Edge 11 := s((9 : Fin 11),root)
def accept (t : Rows 11) : Bool :=
  t.toList.any (fun a => decide (a.red = {first} ∧ a.blue ⊆ (boardEdges 11).erase first)) &&
    t.toList.all (testRow t)

theorem row_sound {t : Rows 11} (ok : ∀ a ∈ t.toList, testRow t a = true)
    (a : Row 11) (ha : a ∈ t.toList) (T : Edges 11) (sub : a.blue ⊆ T) :
    Win a.red T := by
  generalize he : T.card = k
  induction k using Nat.strongRecOn generalizing a T with
  | ind k ih =>
    have v := ok a ha
    unfold testRow at v
    split at v
    · apply done
      intro U hu hc
      have hm : U ∈ targets := List.mem_filter.mpr
        ⟨chooseVertices_complete _ U (by intro i _; simp) _ hc,decide_eq_true hu⟩
      exact of_decide_eq_true ((List.all_eq_true.mp v) U hm)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    obtain ⟨z,hz⟩ := v.1.1
    apply round ⟨z,sub hz⟩
    intro x hx
    obtain ⟨u,hu,hcover⟩ : ∃ u ∈ a.blue, a.blue.erase u ⊆ T.erase x := by
      by_cases h : x ∈ a.blue
      · exact ⟨x,h,erase_subset_erase _ sub⟩
      · refine ⟨z,hz,?_⟩
        intro w hw
        have hmem := (mem_erase.mp hw).2
        exact mem_erase.mpr ⟨fun eq => h (eq ▸ hmem), sub hmem⟩
    obtain ⟨m,hm,hx'⟩ := List.mem_map.mp (List.mem_toFinset.mp (v.1.2 hu))
    subst u
    have good := v.2 m hm
    simp only [valid,decide_eq_true_eq] at good
    obtain ⟨hp,hi,hy,hr,hs⟩ := good
    have hy' := hcover hy
    refine ⟨m.y,hy',pull_win m.p hp ?_⟩
    rw [←hr]
    have sm : (permute m.p ((T.erase x).erase m.y)).card < k := by
      rw [permute,card_image_of_injective _ (Sym2.map.injective m.p.injective),←he]
      exact lt_of_le_of_lt (card_erase_le ..) (card_erase_lt_of_mem hx)
    exact ih _ sm _ (child_mem t m hi) _ (Subset.trans hs
      (image_mono (Sym2.map (⇑m.p)) (erase_subset_erase m.y hcover))) rfl

theorem sound {t : Rows 11} (h : accept t = true) :
    Force (boardEdges 11).card true (boardEdges 11) (fun a _ => Hits a) := by
  simp only [accept,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,ha,hr,hs⟩,ok⟩ := h
  have hf : first ∈ boardEdges 11 := by
    rw [first,boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
    decide
  have g := row_sound ok a ha _ hs
  rw [hr] at g
  have hc : (boardEdges 11).card = ((boardEdges 11).erase first).card + 1 := by
    rw [card_erase_of_mem hf]
    have := card_pos.mpr (show (boardEdges 11).Nonempty from ⟨first,hf⟩)
    omega
  rw [hc,Force]
  refine ⟨first,hf,?_⟩
  unfold Win at g
  simp only [singleton_union] at g
  change Force _ false _ (fun a _ => Hits (insert first a))
  exact g

end Erdos778.RootBlock
