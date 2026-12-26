import Critical11Cost
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}

open Vertex
variable {M : Plan K q c}

open Square.Geom Square.Fault Classical

theorem onList {V : Type} {n : Nat} {p : V → Prop} {L : List V}
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (s : Size p n) (w : Nat) :
    S L (fun y => if p y then w else 0) = n*w := by
  have sz : Size p (part L p).length :=
    ⟨_,ndPart nd _,rfl,fun x => by simp [all]⟩
  rw [←S_part L p (fun _ => w),S_const,sz.unique s]

theorem rowCost (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) {L : List (Vertex M)}
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (v : Vertex M) :
    S L (fun y => diff (induced v y) (edge v y)) =
      (if layer M (· = 0) v then 2*c else 0) + (if layer M (· ∈ M.F++M.U) v then 1 else 0) := by
  have raw := onList nd all (rawSize e cp room v) 1
  have deg := onList nd all (degree e cp room v) 1
  have sum : S L (fun y => (if edge v y then 1 else 0) + diff (induced v y) (edge v y))
      = S L (fun y => if induced v y then 1 else 0) := by
    refine S_eq fun y _ => ?_
    by_cases h : edge v y
    · have t : induced v y := flags _ _ h
      simp [h,t,diff]
    · by_cases g : induced v y <;> simp [g,h,diff]
  rw [S_add,deg,raw,Nat.mul_one,Nat.mul_one] at sum
  exact Nat.add_left_cancel sum

/-- Exact number of ordered discrepancies, including diagonal incidences. -/
theorem exactCost (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) {L : List (Vertex M)}
    (nd : L.Nodup) (all : ∀ x, x ∈ L) :
    distance L L induced edge = (c^2+2*c)*(q-2*c) := by
  have axis : Size (fun t : K => t=0) 1 := ⟨[0],by simp⟩
  have strip : Size (fun t => t ∈ M.F++M.U) (c^2) :=
    ⟨_,M.nZ,M.lz,fun _ => Iff.rfl⟩
  unfold distance
  rw [S_eq (C:=L) (fun v _ => rowCost e cp room nd all v),S_add,
    onList nd all (layerSize M axis) (2*c),onList nd all (layerSize M strip) 1,
    Nat.mul_one,Nat.mul_one,←Nat.mul_add,Nat.add_comm (2*c),Nat.mul_comm]

theorem pullback {V : Type} (n : Nat) (f : Nat → V) (I J : V → V → Prop) :
    distance (List.range n) (List.range n) (fun x y => I (f x) (f y))
      (fun x y => J (f x) (f y)) =
    distance ((List.range n).map f) ((List.range n).map f) I J := by
  simp only [distance,S,List.map_map,Function.comp_def]

end Square.Critical
#print axioms Square.Critical.exactCost
