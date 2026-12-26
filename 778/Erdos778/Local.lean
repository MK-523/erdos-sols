import Erdos778.Replay

/-! # Certificates on subsets of the eleven-vertex board
Each local strategy needs one completed target and a hit on every
forbidden set. Rows specify the cells already held and the part of
the remaining board on which the strategy still needs to play. -/
namespace Erdos778.Local
open Finset Replay
abbrev Cells := Edges 11
structure Task where
  make : List Cells
  stop : List Cells

def wins (q : Task) (b : Cells) : Bool :=
  q.make.any (fun U => decide (U ⊆ b)) &&
    q.stop.all (fun T => decide (¬Disjoint T b))

def goal (q : Task) : Goal (Cell 11) := fun b _ => wins q b = true

theorem wins_mono {q : Task} {b c : Cells} (h : wins q b = true)
    (sub : b ⊆ c) : wins q c = true := by
  simp only [wins,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨U,hU,hu⟩,hit⟩ := h
  exact ⟨⟨U,hU,hu.trans sub⟩,fun T ht hd => hit T ht (hd.mono_right sub)⟩

theorem fav (q : Task) : Favorable (goal q) := by
  intro b r c s sub _ h
  exact wins_mono h sub

variable {q : Task}

def Win (q : Task) (r T : Cells) : Prop :=
  Force T.card false T (fun a _ => wins q (r ∪ a) = true)

theorem done {r : Cells} (h : wins q r = true) (T : Cells) : Win q r T := by
  refine adapt rfl ?_ (force_avoidsPairs id rfl)
  intro a b _ _ _
  exact wins_mono h subset_union_left

theorem round {r T : Edges 11} (hn : T.Nonempty)
    (h : ∀ x ∈ T, ∃ y ∈ T.erase x, Win q (insert y r) ((T.erase x).erase y)) :
    Win q r T := by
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
      change Force k false _ (fun a _ => wins q (r ∪ insert y a) = true)
      simpa only [insert_union,union_insert] using hw

def steps : List ℕ → List (Move 11)
  | x::y::i::l => ⟨cell x,Equiv.refl _,cell y,i⟩ :: steps l
  | _ => []

def valid (t : Rows 11) (a : Row 11) (m : Move 11) : Bool :=
  decide (m.i < t.size ∧ m.y ∈ a.blue.erase m.x ∧
    (child t m).red = insert m.y a.red ∧
    (child t m).blue ⊆ (a.blue.erase m.x).erase m.y)

def testRow (q : Task) (t : Rows 11) (a : Row 11) : Bool :=
  if a.leaf then wins q a.red
  else
    let ms := steps a.data
    decide (a.blue.Nonempty ∧ a.blue ⊆ (ms.map Move.x).toFinset) &&
      ms.all (valid t a)

def accept (q : Task) (r T : Cells) (t : Rows 11) : Bool :=
  t.toList.any (fun a => decide (a.red = r ∧ a.blue ⊆ T)) &&
    t.toList.all (testRow q t)

theorem row_sound {t : Rows 11} (ok : ∀ a ∈ t.toList, testRow q t a = true)
    (a : Row 11) (ha : a ∈ t.toList) (T : Edges 11) (sub : a.blue ⊆ T) :
    Win q a.red T := by
  generalize he : T.card = k
  induction k using Nat.strongRecOn generalizing a T with
  | ind k ih =>
    have v := ok a ha
    unfold testRow at v
    split at v
    · exact done v T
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
    obtain ⟨hi,hy,hr,hs⟩ := good
    have hy' := hcover hy
    refine ⟨m.y,hy',?_⟩
    rw [←hr]
    have sm : ((T.erase x).erase m.y).card < k := by
      rw [←he]
      exact lt_of_le_of_lt (card_erase_le ..) (card_erase_lt_of_mem hx)
    exact ih _ sm _ (child_mem t m hi) _ (Subset.trans hs (erase_subset_erase m.y hcover)) rfl

theorem sound {r T : Cells} {t : Rows 11} (h : accept q r T t = true) :
    Win q r T := by
  simp only [accept,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,ha,hr,hs⟩,ok⟩ := h
  rw [←hr]
  exact row_sound ok a ha _ hs

theorem second {T : Cells} {t : Rows 11} (h : accept q ∅ T t = true) :
    Force T.card false T (goal q) := by
  have h' := sound h
  simp only [Win,empty_union] at h'
  exact h'

theorem first {T : Cells} {x : Cell 11} {t : Rows 11} (hx : x ∈ T)
    (h : accept q {x} (T.erase x) t = true) : Force T.card true T (goal q) := by
  have e : T.card = (T.erase x).card + 1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
    omega
  rw [e,Force]
  have h' := sound h
  simp only [Win,singleton_union] at h'
  exact ⟨x,hx,h'⟩

end Erdos778.Local
