import BallLabel11

namespace E552.Ball

/-- Greedily choose centers. Until m have been chosen the existing
list misses some graph, which can be appended as the next center. -/
theorem pack {N r m : Nat} {P : Rows → Prop}
    (lower : ∀ L : List Rows, Net N r P L → m ≤ L.length) :
    ∃ F : Nat → Rows, (∀ i, i<m → P (F i)) ∧
      ∀ i j, i<j → j<m → ¬ Close N r (F j) (F i) := by
  induction m with
  | zero => exact ⟨fun _ _ => [],by simp⟩
  | succ m ih =>
    obtain ⟨F,valid,apart⟩ := ih (fun L h => Nat.le_of_succ_le (lower L h))
    let L := (List.range m).map F
    have missed : ∃ H, P H ∧ ∀ i, i<m → ¬ Close N r H (F i) := by
      apply Classical.byContradiction
      intro no
      have net : Net N r P L := by
        intro H p
        apply Classical.byContradiction
        intro absent
        exact no ⟨H,p,fun i hi near => absent
          ⟨F i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,near⟩⟩
      have len := lower L net
      simp [L] at len
      omega
    obtain ⟨H,p,far⟩ := missed
    refine ⟨fun i => if i=m then H else F i,?_,?_⟩
    · intro i hi
      by_cases h : i=m
      · simpa [h] using p
      · simpa [h] using valid i (by omega)
    · intro i j ij jm
      have lt : i<m := by omega
      have ne : i≠m := Nat.ne_of_lt lt
      by_cases h : j=m
      · simpa [h,ne] using far i lt
      · simpa [h,ne] using apart i j ij (by omega)

end E552.Ball
#print axioms E552.Ball.pack
