import Erdos778.Certificate
import Erdos778.Pairs

/-! # Executable certificate format for a K4 blocking strategy
The parser, enumerations and choice of defaults have no soundness role.
We check the decoded positions, all replies and the leaf witnesses. -/
namespace Erdos778.Replay
open Finset

abbrev Cell := Edge 9
abbrev Edges := Finset Cell
abbrev V := Fin 9

def cellList : List Cell :=
  (List.finRange 9).flatMap fun j =>
    ((List.finRange 9).filter fun i => i < j).map fun i => s(i,j)

def cell (i : ℕ) : Cell := cellList[i]?.getD s((0 : V), (1 : V))

def decode (m : ℕ) : Edges :=
  (((List.range 36).filter fun i => m.testBit i).map cell).toFinset

structure Row where
  red : Edges
  blue : Edges
  leaf : Bool
  data : List ℕ
  deriving Inhabited

def parseLine (s : String) : Row :=
  match (s.splitOn " ").map (fun t => t.toNat?.getD 0) with
  | r :: b :: tag :: dat => ⟨decode r,decode b,tag == 0,dat⟩
  | _ => default

def parseRows (s : String) : Array Row :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).toArray.map parseLine

def vertex (i : ℕ) : V := ⟨i%9,Nat.mod_lt _ (by decide)⟩

def permutation (l : List ℕ) : Equiv.Perm V :=
  let f := fun i : V => vertex (l[i.val]?.getD 0)
  let g := fun j : V => ((List.finRange 9).find? fun i => f i == j).getD 0
  if h : (∀ i : V, g (f i) = i) ∧ (∀ i : V, f (g i) = i) then
    ⟨f,g,h.1,h.2⟩
  else Equiv.refl _

structure Move where
  x : Cell
  p : Equiv.Perm V
  y : Cell
  i : ℕ

def moves : List ℕ → List Move
  | x::a::b::c::d::e::f::g::h::j::y::i::l =>
    ⟨cell x, permutation [a,b,c,d,e,f,g,h,j],cell y,i⟩ :: moves l
  | _ => []

def mates : List ℕ → List (Cell × Cell)
  | x::y::l => (cell x,cell y) :: (cell y,cell x) :: mates l
  | _ => []

def partner : List (Cell × Cell) → Cell → Cell
  | [], x => x
  | (a,b) :: ps, x => if a = x then b else partner ps x

abbrev Rows := Array Row

def child (t : Rows) (m : Move) := t[m.i]?.getD default

def moveOK (t : Rows) (a : Row) (m : Move) : Bool :=
  let r := permute m.p (insert m.x a.red)
  let b := permute m.p a.blue
  decide (m.i < t.size ∧ m.y ∈ remaining r b ∧
    (child t m).red = r ∧ (child t m).blue = insert m.y b)

def hit (r b : Edges) (f : Cell → Cell) (T : Edges) : Bool :=
  decide (Disjoint T b → ∃ x ∈ T \ r, f x ∈ T \ r ∧ f x ≠ x ∧ f (f x) = x)

def leafOK (a : Row) : Bool :=
  let f := partner (mates a.data)
  decide (a.red ∪ a.blue ⊆ boardEdges 9 ∧ Disjoint a.red a.blue) &&
    (cliqueTargets 9 4).all (hit a.red a.blue f)

def nodeOK (t : Rows) (a : Row) : Bool :=
  let ms := moves a.data
  let S := remaining a.red a.blue
  decide (S ≠ ∅ ∧ S ⊆ (ms.map Move.x).toFinset) && ms.all (moveOK t a)

def checkRow (t : Rows) (a : Row) : Bool := if a.leaf then leafOK a else nodeOK t a

def empty (a : Row) : Bool := decide (a.red = ∅ ∧ a.blue = ∅)

def check (t : Rows) : Bool :=
  t.toList.any empty && t.toList.all (checkRow t)

theorem child_mem (t : Rows) (m : Move) (h : m.i < t.size) : child t m ∈ t.toList := by
  have g : child t m = t[m.i] := by simp [child,h]
  rw [g]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

def LeafRule : Prop :=
  ∀ a : Row, leafOK a = true → Defend a.red a.blue false

theorem row_sound (hl : LeafRule) {t : Rows}
    (ok : ∀ a ∈ t.toList, checkRow t a = true) (a : Row) (ha : a ∈ t.toList) :
    Defend a.red a.blue false := by
  generalize he : (remaining a.red a.blue).card = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    have h := ok a ha
    unfold checkRow at h
    split at h
    · exact hl a h
    simp only [nodeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine all_red ?_ (fun e => False.elim (h.1.1 e))
    intro x hx
    obtain ⟨m,hm,hmx⟩ := List.mem_map.mp (List.mem_toFinset.mp (h.1.2 hx))
    subst x
    have good := h.2 m hm
    simp only [moveOK,decide_eq_true_eq] at good
    obtain ⟨hi,hy,hr,hb⟩ := good
    apply defend_perm m.p
    apply one_blue hy
    rw [←hr,←hb]
    apply ih _ _ _ (child_mem t m hi) rfl
    rw [hr,hb,after_blue,card_erase_of_mem hy,remaining_perm,
        card_image_of_injective _ (Sym2.map.injective m.p.injective),after_red,
        card_erase_of_mem hx,he]
    have := card_pos.mpr (show (remaining a.red a.blue).Nonempty from ⟨m.x,hx⟩)
    omega

theorem sound (hl : LeafRule) {t : Rows} (h : check t = true) : ¬ AliceWinsClique 9 := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨⟨a,ha,he⟩,ok⟩ := h
  have g := row_sound hl ok a ha
  simp only [empty,decide_eq_true_eq] at he
  rw [he.1,he.2] at g
  exact (defend_start 9).mp g

theorem leaf_rule : LeafRule := by
  intro a h
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hit] at h
  exact nine_pairs_leaf h.1.1 h.1.2 (partner (mates a.data)) h.2

theorem replay_sound {t : Rows} (h : check t = true) : ¬ AliceWinsClique 9 :=
  sound leaf_rule h

end Erdos778.Replay
