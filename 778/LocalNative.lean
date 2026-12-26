import Erdos778.Assemble

/-! # A seven-spoke position with a complete red four-clique
Run node K11/factor.js in 778 first. -/
namespace Erdos778.Local
open Finset Replay
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def red : Cells := cliqueEdges {0,1,2,3} ∪ {s(0,8),s(7,10)}
def blue : Cells := {s(0,10),s(1,10),s(2,10),s(3,10),s(4,10),s(5,10),s(6,10)}
def inside : Cells := decode 2097088
def outside : Cells := decode 34356221444096
def spare : Cells := remaining red blue \ (inside ∪ outside)

def job1 : Local.Task :=
  ⟨([17472, 557120,
    1082368, 18560, 589952,
    1116160, 20736, 655616,
    1183744, 25088, 786944,
    1318912,
    1589248] : List ℕ).map (decode (n := 11)),
   ([448, 7168, 229376, 704, 11264, 360448, 19648, 622784,
    1149952, 21824, 688448,
    1217536, 26176, 819776,
    1352704,
    1623104, 22912, 721280,
    1251328, 27264, 852608,
    1386496,
    1656960,
    1724672,
    1860096] : List ℕ).map (decode (n := 11))⟩
private def t1 : Rows 11 := parseRows 11 (include_str "K11/attack.txt")

def job2 : Local.Task :=
  ⟨([0] : List ℕ).map (decode (n := 11)),
   ([26422638804992,
    34902900736,
    38690357248,
    43018878976,
    51675922432,
    39229325312,
    43557847040,
    52214890496,
    47345303552,
    56002347008,
    60330868736,
    9002257743872,
    9964359778304,
    11063904960512,
    13262995324928,
    10033081352192,
    11132626534400,
    13331716898816,
    12094728568832,
    14293818933248,
    15393364115456,
    17798881345536,
    18764712116224,
    19868518711296,
    22076131901440,
    18833968463872,
    19937775058944,
    22145388249088,
    20903605829632,
    23111219019776,
    24215025614848] : List ℕ).map (decode (n := 11))⟩
private def t2 : Rows 11 := parseRows 11 (include_str "K11/outside.txt")

def job3 : Local.Task :=
  ⟨([0] : List ℕ).map (decode (n := 11)),
   ([25165824,
    3221225472,
    824633720832] : List ℕ).map (decode (n := 11))⟩
private def t3 : Rows 11 := parseRows 11 (include_str "K11/mates.txt")

private theorem attack_ok :
    accept job1 {cell 6} (inside.erase (cell 6)) t1 = true := by native_decide
private theorem outside_ok : accept job2 ∅ outside t2 = true := by native_decide
private theorem mates_ok : accept job3 ∅ spare t3 = true := by native_decide

theorem position :
    red ∪ blue ⊆ boardEdges 11 ∧ Disjoint red blue ∧ red.card = 8 ∧
    blue.card = 7 ∧ (remaining red blue).card = 40 := by native_decide

/-- Bob to play. One strategy guarantees a blue K4 and prevents every red K5. -/
theorem seven_spokes : Both red blue := by
  apply assemble (q := job1) (u := job2) (v := job3)
    (S := inside) (T := outside) (V := spare) position.2.1
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · exact first (by native_decide) attack_ok
  · exact second outside_ok
  · exact second mates_ok

#print axioms position
#print axioms seven_spokes
end Erdos778.Local
