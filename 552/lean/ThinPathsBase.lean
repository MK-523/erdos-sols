import Defect

namespace E552.Thin
open E552.Defect

structure PairList (N : Nat) (L : List Nat) (X Y : Nat → Nat) : Prop where
  nx : (L.map X).Nodup
  ny : (L.map Y).Nodup
  bx : ∀ i ∈ L, X i < N
  by' : ∀ i ∈ L, Y i < N
  ne : ∀ i ∈ L, X i ≠ Y i

def mid (G : Rows) (x z : Nat) : Nat :=
  ((G x).filter (fun v => decide (v ∈ G z))).headD 0

def paths (N : Nat) (G : Rows) (x y : Nat) : List Nat :=
  (V N).filter fun z => decide (x ≠ z ∧ y ≠ z ∧ mid G x z ≠ y ∧
    mid G y z ≠ x ∧ mid G x z ≠ mid G y z ∧ mid G x z ∈ G x ∧
    mid G x z ∈ G z ∧ mid G y z ∈ G y ∧ mid G y z ∈ G z)

variable {N x y z : Nat} {G : Rows}

theorem paths_iff : z ∈ paths N G x y ↔ z<N ∧ x ≠ z ∧ y ≠ z ∧ mid G x z ≠ y ∧
    mid G y z ≠ x ∧ mid G x z ≠ mid G y z ∧ mid G x z ∈ G x ∧
    mid G x z ∈ G z ∧ mid G y z ∈ G y ∧ mid G y z ∈ G z := by
  simp only [paths, V, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem paths_spec (hz : z ∈ paths N G x y) :
    z<N ∧ x ≠ z ∧ y ≠ z ∧ mid G x z ≠ y ∧
    mid G y z ≠ x ∧ mid G x z ≠ mid G y z ∧ mid G x z ∈ G x ∧
    mid G x z ∈ G z ∧ mid G y z ∈ G y ∧ mid G y z ∈ G z := paths_iff.mp hz

theorem paths_nodup (N : Nat) (G : Rows) (x y : Nat) : (paths N G x y).Nodup :=
  List.filter_sublist.nodup List.nodup_range

def sameLink (a b x y : Nat) : Prop := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

instance (a b x y : Nat) : Decidable (sameLink a b x y) := by
  unfold sameLink
  infer_instance

def path_sum (N : Nat) (G : Rows) (L : List Nat) (X Y : Nat → Nat)
    (f : Nat → Nat → Nat) := S L (fun i => S (paths N G (X i) (Y i)) (f i))

end E552.Thin
