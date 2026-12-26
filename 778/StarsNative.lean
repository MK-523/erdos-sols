import Erdos778.Adaptive

/-! # Opposing stars with 41 free edges
Run node K11/stars.js from 778 before checking. -/
namespace Erdos778.Local.Stars
open Finset Replay
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def red : Cells :=
  {s(0,1),s(0,2),s(0,3),s(0,4),s(0,5),s(0,6),s(7,10)}
def blue : Cells := {s(0,10),s(1,10),s(2,10),s(3,10),s(4,10),s(5,10),s(6,10)}

def S : Cells := decode 8692743240628
def D : Cells := decode 26491628814336
def rest : Cells := remaining red blue \ (S ∪ D)
def inside : Cells := decode 2063280
def triangles : List Cells := ([52, 388, 6148, 196612, 656, 
    10256, 327696, 18560, 589952, 1116160, 
    800, 12320, 393248, 20736, 655616, 
    1183744, 25088, 786944, 1318912, 1589248] : List ℕ).map (decode (n := 11))
def mainJob : Local.Task :=
  ⟨triangles, ([948, 14388, 458804, 22916, 721284, 
    1251332, 27280, 852624, 1386512, 1656960, 
    29472, 918304, 1454112, 1724672, 1860096, 
    29360180, 46137732, 79697924, 146997252, 54526608, 
    88090640, 155516944, 104876160, 172556416, 206637056, 
    58721056, 92287008, 159776800, 109072640, 176816384, 
    210898944, 117465600, 185336320, 219422720, 236470272, 
    3758096436, 5905580420, 10200553476, 18790678532, 6979322512, 
    11274299408, 19864551440, 13421791360, 22012297344, 26307790848, 
    7516193568, 11811172384, 20401487904, 13958664448, 22549233920, 
    26844729344, 15032410624, 23623107072, 27918606336, 30066360320, 
    962072674356, 1511828488580, 2611340122116, 4810363568132, 1786706395792, 
    2886218033168, 5085241606160, 3435973855360, 5634997682304, 6734509836288, 
    1924145349408, 3023656988704, 5222680625184, 3573412811008, 5772436701440, 
    6871948857344, 3848290722304, 6047314739712, 7146826899456, 7696582983680] : List ℕ).map (decode (n := 11))⟩

def six : Local.Task :=
  ⟨triangles, ([948, 14388, 458804, 22916, 721284, 
    1251332, 27280, 852624, 1386512, 1656960, 
    29472, 918304, 1454112, 1724672, 1860096, 
    10256, 327696, 18560, 589952, 12320, 
    393248, 20736, 655616] : List ℕ).map (decode (n := 11))⟩

def outside : Local.Task := ⟨[∅], ([34630270976, 8864814596096, 17661173956608, 26422638804992] : List ℕ).map (decode (n := 11))⟩
def unused : Local.Task := ⟨[∅], []⟩
def mate : Cell 11 → Cell 11 :=
  partner (mates [22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42])

private def t1 := parseRows 11 (include_str "K11/onPair.txt")
private def t2 := parseRows 11 (include_str "K11/onSpoke.txt")
private def t3 := parseRows 11 (include_str "K11/tetra.txt")
private def reps : List (Move 11) :=
  moves (((include_str "K11/reductions.txt").splitOn " ").map fun s => s.toNat?.getD 0)

private theorem pair_ok :
    accept six {cell 4} (inside.erase (cell 4)) t1 = true := by native_decide
private theorem spoke_ok : accept six {cell 2} inside t2 = true := by native_decide
private theorem outside_ok : accept outside ∅ D t3 = true := by native_decide

theorem strategy : Force S.card false S (goal mainJob) := by
  apply reduce_sound (a := cell 2) (b := cell 22) (ms := reps)
  · native_decide
  · unfold responds
    exact local_move (u := six) (I := inside.erase (cell 4)) (f := mate) (y := cell 4) (by native_decide) (by native_decide)
      (sound pair_ok) (by native_decide)
  · unfold responds
    exact local_move (u := six) (I := inside) (f := mate) (y := cell 2) (by native_decide) (by native_decide)
      (sound spoke_ok) (by native_decide)

theorem position : red ∪ blue ⊆ boardEdges 11 ∧ Disjoint red blue ∧
    red.card = 7 ∧ blue.card = 7 ∧ (remaining red blue).card = 41 := by native_decide

theorem opposite_stars :
    Force (remaining red blue).card false (remaining red blue)
      (fun B R => 4 ≤ score (blue ∪ B) ∧ score (red ∪ R) ≤ 4) := by
  have skip : Force rest.card false rest (goal unused) := by
    refine adapt rfl ?_ (force_avoidsPairs id rfl)
    intro a b _ _ _
    simp [goal,wins,unused]
  exact assemble_turn (r := red) (b := blue) (q := mainJob) (u := outside) (v := unused)
    (S := S) (T := D) (V := rest) position.2.1 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) strategy (second outside_ok) skip

#print axioms position
#print axioms strategy
#print axioms opposite_stars
end Erdos778.Local.Stars
