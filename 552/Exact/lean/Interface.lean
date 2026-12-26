import Diagonal
import Wave
import MatRec
import Fold

namespace E552
open PowerTrace

structure Valid93 (G : Rows) : Prop where
  g : Simple 93 G
  u : UniqueCommon 93 G
  reg : ∀ x, x < 93 → (G x).length = 10

def cell (v : Nat → Int → Nat) (ν : Nat → Nat) (i : Nat) : List Nat :=
  (List.range (ν i)).map (fun t : Nat => v i t)

structure Cycles93 (G : Rows) (u : W) (ν : Nat → Nat) (v : Nat → Int → Nat) : Prop where
  nd : u.Nodup
  lower : ∀ i ∈ u, 3 ≤ ν i
  idx : ∀ i ∈ u, DefectIndex 93 G (v i)
  period : ∀ i ∈ u, ∀ t : Int, v i (t + ν i) = v i t
  cover : (u.flatMap (cell v ν)).Perm (List.range 93)

structure Partition93 (u : W) (s : Rows) : Prop where
  nd : u.Nodup
  nonempty : ∀ i ∈ u, s i ≠ []
  cover : (u.flatMap s).Perm (List.range 93)

def Counts (G : Rows) (u : W) (s : Rows) (C : Matrix) : Prop :=
  ∀ i ∈ u, ∀ x ∈ s i, ∀ j ∈ u, overlap (s j) (G x) = C i j

def coarse (G : Rows) (ν : Nat → Nat) (v : Nat → Int → Nat) : Matrix :=
  fun i j => overlap (cell v ν j) (G (v i 0))

def waveBit (G : Rows) (v : Nat → Int → Nat) (i j : Nat) : Matrix :=
  fun a b => blockBit G (v i) (v j) a b

structure Refinement93 (G : Rows) (u : W) (C : Matrix) (w : W) (s : Rows)
    (D : Matrix) (π : Nat → Nat) : Prop where
  part : Partition93 w s
  counts : Counts G w s D
  missing : ∀ i ∈ w, ∀ x ∈ s i, ∀ j ∈ w,
    overlap (s j) (defect 93 G x) + (if i = j then 1 else 0) = blockIndicator π i j
  fold : Folded u w C D π
  div : 3 ∣ tr w D

end E552

