import Erdos778.Certificate
import Erdos778.Pairs

/-! # Executable certificate format for clique comparisons
The parser, enumerations and choice of defaults have no soundness role.
We check the decoded positions, all replies and the leaf witnesses. -/
namespace Erdos778.Replay
open Finset

abbrev Cell (n : ℕ) := Edge n
abbrev Edges (n : ℕ) := Finset (Cell n)

variable {n : ℕ} [NeZero n]

def cellList (n : ℕ) : List (Cell n) :=
  (List.finRange n).flatMap fun j =>
    ((List.finRange n).filter fun i => i < j).map fun i => s(i,j)

def cell (i : ℕ) : Cell n := (cellList n)[i]?.getD s((0 : Fin n), (0 : Fin n))

def decode (m : ℕ) : Edges n :=
  (((List.range (n*(n-1)/2)).filter fun i => m.testBit i).map cell).toFinset

structure Row (n : ℕ) where
  red : Edges n
  blue : Edges n
  leaf : Bool
  data : List ℕ
  deriving Inhabited

def parseLine (s : String) : Row n :=
  match (s.splitOn " ").map (fun t => t.toNat?.getD 0) with
  | r :: b :: tag :: dat => ⟨decode r,decode b,tag == 0,dat⟩
  | _ => default

def parseRows (n : ℕ) [NeZero n] (s : String) : Array (Row n) :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).toArray.map parseLine

def vertex (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩

def permutation (l : List ℕ) : Equiv.Perm (Fin n) :=
  let f := fun i : Fin n => vertex (n := n) (l[i.val]?.getD 0)
  let g := fun j : Fin n => ((List.finRange n).find? fun i => f i == j).getD 0
  if h : (∀ i : Fin n, g (f i) = i) ∧ (∀ i : Fin n, f (g i) = i) then
    ⟨f,g,h.1,h.2⟩
  else Equiv.refl _

structure Move (n : ℕ) where
  x : Cell n
  p : Equiv.Perm (Fin n)
  y : Cell n
  i : ℕ

def movesAux : ℕ → List ℕ → List (Move n)
  | k+1, x::l =>
    match l.drop n with
    | y::i::rest => ⟨cell x, permutation (l.take n),cell y,i⟩ :: movesAux k rest
    | _ => []
  | _, _ => []

def moves (l : List ℕ) : List (Move n) := movesAux l.length l

def mates : List ℕ → List (Cell n × Cell n)
  | x::y::l => (cell x,cell y) :: (cell y,cell x) :: mates l
  | _ => []

def partner : List (Cell n × Cell n) → Cell n → Cell n
  | [], x => x
  | (a,b) :: ps, x => if a = x then b else partner ps x

abbrev Rows (n : ℕ) := Array (Row n)

def child (t : Rows n) (m : Move n) := t[m.i]?.getD default

def moveOK (t : Rows n) (a : Row n) (m : Move n) : Bool :=
  let r := permute m.p (insert m.x a.red)
  let b := permute m.p a.blue
  decide (m.i < t.size ∧ m.y ∈ remaining r b ∧
    (child t m).red = r ∧ (child t m).blue = insert m.y b)

def hit (r b : Edges n) (f : Cell n → Cell n) (T : Edges n) : Bool :=
  decide (Disjoint T b → ∃ x ∈ T \ r, f x ∈ T \ r ∧ f x ≠ x ∧ f (f x) = x)

/-- Smaller boards supply the vertex mask of a blue clique. From nine
vertices on, Ramsey's theorem permits a floor of three in the comparison. -/
def blueSet (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i.val

/-- Share the 126 four-sets across all nine-vertex leaves. -/
def fourList (n : ℕ) : List (Edges n) :=
  if h : n = 9 then h.symm ▸ cliqueTargets 9 4 else cliqueTargets n 4

theorem fourList_eq (n : ℕ) : fourList n = cliqueTargets n 4 := by
  by_cases h : n = 9
  · subst n
    simp [fourList]
  · simp [fourList,h]

def leafOK (a : Row n) : Bool :=
  decide (a.red ∪ a.blue ⊆ boardEdges n ∧ Disjoint a.red a.blue) &&
    if 9 ≤ n then
      (fourList n).all (hit a.red a.blue (partner (mates a.data)))
    else
      let U := blueSet n (a.data.headD 0)
      decide (cliqueEdges U ⊆ a.blue) &&
        (cliqueTargets n (U.card+1)).all (hit a.red a.blue (partner (mates a.data.tail)))

def nodeOK (t : Rows n) (a : Row n) : Bool :=
  let ms : List (Move n) := moves a.data
  let S := remaining a.red a.blue
  decide (S ≠ ∅ ∧ S ⊆ (ms.map Move.x).toFinset) && ms.all (moveOK t a)

def checkRow (t : Rows n) (a : Row n) : Bool := if a.leaf then leafOK a else nodeOK t a

def empty (a : Row n) : Bool := decide (a.red = ∅ ∧ a.blue = ∅)

def check (t : Rows n) : Bool :=
  t.toList.any empty && t.toList.all (checkRow t)

theorem child_mem (t : Rows n) (m : Move n) (h : m.i < t.size) : child t m ∈ t.toList := by
  have g : child t m = t[m.i] := by simp [child,h]
  rw [g]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

def LeafRule (n : ℕ) [NeZero n] : Prop :=
  ∀ a : Row n, leafOK a = true → Defend a.red a.blue false

theorem row_sound (hl : LeafRule n) {t : Rows n}
    (ok : ∀ a ∈ t.toList, checkRow t a = true) (a : Row n) (ha : a ∈ t.toList) :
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

theorem sound (hl : LeafRule n) {t : Rows n} (h : check t = true) : ¬ AliceWinsClique n := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨⟨a,ha,he⟩,ok⟩ := h
  have g := row_sound hl ok a ha
  simp only [empty,decide_eq_true_eq] at he
  rw [he.1,he.2] at g
  exact (defend_start n).mp g

theorem blue_lower {b : Edges n} {U : Finset (Fin n)} (h : cliqueEdges U ⊆ b) :
    U.card ≤ score b := by
  have hc : (graphOf b).IsClique ↑U := by
    intro x hx y hy hxy
    exact ⟨h (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩),hxy⟩
  exact hc.card_le_cliqueNum

theorem leaf_rule : LeafRule n := by
  intro a h
  by_cases hn : 9 ≤ n
  · simp only [leafOK,if_pos hn,fourList_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hit] at h
    refine pairs_leaf (k := 3) h.1.1 h.1.2 (cliqueTargets_cover n 4)
      (.inr ?_) (partner (mates a.data)) h.2
    intro R B hu _
    exact (ramsey34_ge hn hu).symm
  · simp only [leafOK,if_neg hn,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hit] at h
    let U := blueSet n (a.data.headD 0)
    exact pairs_leaf (k := U.card) h.1.1 h.1.2 (cliqueTargets_cover n (U.card+1))
      (.inl (blue_lower h.2.1)) (partner (mates a.data.tail)) h.2.2

theorem replay_sound {t : Rows n} (h : check t = true) : ¬ AliceWinsClique n :=
  sound leaf_rule h

end Erdos778.Replay
