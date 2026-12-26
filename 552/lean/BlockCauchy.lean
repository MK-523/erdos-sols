import BlockBase

namespace E552.Block
open E552.Defect E552.Diam E552.PosSpec
variable {N : Nat} {X Y : List Nat} {G : Rows}

private theorem cauchy (L : List Nat) (f : Nat → Nat) :
    S L f * S L f ≤ L.length * S L (fun x => f x * f x) := by
  have h : S L (fun x => S L (fun y => f x * f y + f x * f y)) ≤
      S L (fun x => S L (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => (square (f x) (f y)).1
  have t : S L (fun x => f x * S L f) = S L f * S L f := by
    rw [← S_mul]
    exact S_eq fun _ _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem monotone_hits {A B : List Nat} (nd : A.Nodup) (sub : A ⊆ B) (G : Rows)
    (j : Nat) : hits G A j ≤ hits G B j := by
  unfold hits
  apply (List.filter_sublist.nodup nd).length_le_of_subset
  exact fun _ h => List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩

private theorem diagonal {i : Nat} (nd : X.Nodup) (hi : i ∈ X) (c : Nat) :
    S X (fun j => if i=j then c else 0) = c := by
  have sub : [i] ⊆ X := by simpa
  have e := S_sub (by simp : [i].Nodup) nd sub (fun _ => c)
  rw [S_const,List.length_singleton,Nat.one_mul] at e
  simpa only [List.mem_singleton,eq_comm] using e.symm

/-- The diagonal contribution is exactly the number of incidences in Y.
    The remaining contributions are bounded by the capped pair overlaps. -/
theorem capped_cauchy {c : Nat} (nx : X.Nodup) (bx : Valid N X) (ny : Y.Nodup)
    (by' : Valid N Y) (cap : Y.length ≤ c) :
    let E := S Y (hits (D N G) X)
    E*E ≤ Y.length*(E + cost N G c X) := by
  let H := D N G
  let F := fun v => if v ∈ Y then hits H X v else 0
  have s : Simple N H := simple_D N G
  have ysub : Y ⊆ V N := fun y hy => List.mem_range.mpr (by' y hy)
  have eq : S Y (fun v => hits H X v * hits H X v) =
      S X (fun i => S (H i) F) := by
    rw [weighted s bx,S_sub ny List.nodup_range ysub]
    refine S_eq fun v _ => ?_
    by_cases e : v ∈ Y <;> simp [F,e]
  apply Nat.le_trans (cauchy Y (hits H X))
  apply Nat.mul_le_mul_left
  change _ ≤ S Y (hits H X) + _
  rw [eq,hits_swap s by' bx,cost,← S_add]
  refine S_le fun i hi => ?_
  let A := (H i).filter fun v => decide (v ∈ Y)
  have ib := bx i hi
  have nd : A.Nodup := List.filter_sublist.nodup (s.nodup i ib)
  have sub : A ⊆ H i := List.filter_sublist.subset
  have sy : A ⊆ Y := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have ba : Valid N A := fun _ h => s.bound i ib _ (sub h)
  have e : S (H i) F = S A (hits H X) := by simp [A,F,S_filter]
  rw [e,hits_swap s ba bx,← diagonal nx hi (hits H Y i),← S_add]
  refine S_le fun j _ => ?_
  by_cases eq : i = j
  · subst j
    simpa using monotone_hits nd sy H i
  · rw [if_neg eq,if_neg eq,Nat.zero_add]
    refine Nat.le_min.mpr ⟨?_,monotone_hits nd sub H j⟩
    exact Nat.le_trans (monotone_hits nd sy H j) (Nat.le_trans List.filter_sublist.length_le cap)

#print axioms capped_cauchy
end E552.Block

