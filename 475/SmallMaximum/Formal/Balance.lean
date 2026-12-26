import Std

namespace S475

/-- Each pair is one piece, already split into two lists. -/
abbrev Pieces := List (List Int × List Int)

/-- Read the pieces in their original order, including all multiplicities. -/
def labels (pieces : Pieces) : List Int :=
  (pieces.map fun p => p.1 ++ p.2).flatten

/-- An orientation may interchange the two lists in each piece independently.
It cannot split either list or move labels between pieces. -/
inductive Oriented : Pieces → List Int → List Int → Prop
  | nil : Oriented [] [] []
  | keep {ps : Pieces} {L R : List Int} (A B : List Int) :
      Oriented ps L R → Oriented ((A,B) :: ps) (A ++ L) (B ++ R)
  | flip {ps : Pieces} {L R : List Int} (A B : List Int) :
      Oriented ps L R → Oriented ((A,B) :: ps) (B ++ L) (A ++ R)

private theorem groupSides (A B L R : List Int) :
    ((A ++ L) ++ (B ++ R)).Perm ((A ++ B) ++ (L ++ R)) := by
  simpa only [List.append_assoc] using
    (List.Perm.append_left A
      (List.Perm.append_right R (List.perm_append_comm (l₁ := L) (l₂ := B))))

theorem Oriented.perm {ps : Pieces} {L R : List Int} (o : Oriented ps L R) :
    (L ++ R).Perm (labels ps) := by
  induction o with
  | nil => exact List.Perm.refl []
  | @keep ps L R A B _ ih =>
    change ((A ++ L) ++ (B ++ R)).Perm ((A ++ B) ++ labels ps)
    exact (groupSides A B L R).trans (List.Perm.append_left (A ++ B) ih)
  | @flip ps L R A B _ ih =>
    change ((B ++ L) ++ (A ++ R)).Perm ((A ++ B) ++ labels ps)
    exact (groupSides B A L R).trans (List.Perm.append List.perm_append_comm ih)

theorem Oriented.total {ps : Pieces} {L R : List Int} (o : Oriented ps L R) :
    L.sum + R.sum = (labels ps).sum := by
  induction o with
  | nil => simp [labels]
  | @keep ps L R A B _ ih =>
    change _ = ((A ++ B) ++ labels ps).sum
    simp only [List.sum_append]
    omega
  | @flip ps L R A B _ ih =>
    change _ = ((A ++ B) ++ labels ps).sum
    simp only [List.sum_append]
    omega

/-- After orienting the tail, choose the sign of the next difference
opposite to the sign of the accumulated difference. -/
def orient : Pieces → List Int × List Int
  | [] => ([], [])
  | (A,B) :: ps =>
    let (L,R) := orient ps
    if (L.sum ≤ R.sum ∧ B.sum ≤ A.sum) ∨ (R.sum ≤ L.sum ∧ A.sum ≤ B.sum) then
      (A ++ L, B ++ R)
    else (B ++ L, A ++ R)

theorem orient_ok (ps : Pieces) :
    Oriented ps (orient ps).1 (orient ps).2 := by
  induction ps with
  | nil => exact Oriented.nil
  | cons p ps ih =>
    obtain ⟨A,B⟩ := p
    obtain ⟨L,R,h⟩ : ∃ L R, orient ps = (L,R) := ⟨_,_,rfl⟩
    rw [h] at ih
    rw [orient,h]
    dsimp only
    split
    · exact Oriented.keep A B ih
    · exact Oriented.flip A B ih

theorem orient_bound (ps : Pieces) (bound : Nat)
    (small : ∀ p ∈ ps, (p.1.sum - p.2.sum).natAbs ≤ bound) :
    ((orient ps).1.sum - (orient ps).2.sum).natAbs ≤ bound := by
  induction ps with
  | nil => simp [orient]
  | cons p ps ih =>
    obtain ⟨A,B⟩ := p
    have ab : (A.sum - B.sum).natAbs ≤ bound := small (A,B) (by simp)
    have lr := ih (fun p hp => small p (List.mem_cons_of_mem _ hp))
    obtain ⟨L,R,h⟩ : ∃ L R, orient ps = (L,R) := ⟨_,_,rfl⟩
    rw [h] at lr
    rw [orient,h]
    dsimp only at lr ⊢
    split <;> simp only [List.sum_append] <;> omega

theorem exists_balanced (ps : Pieces) (bound : Nat)
    (small : ∀ p ∈ ps, (p.1.sum - p.2.sum).natAbs ≤ bound) :
    ∃ L R : List Int, Oriented ps L R ∧ (L ++ R).Perm (labels ps) ∧
      (L.sum - R.sum).natAbs ≤ bound :=
  ⟨_, _, orient_ok ps, (orient_ok ps).perm, orient_bound ps bound small⟩

/-- Equivalent statement with an integer bound, useful for band inequalities. -/
theorem exists_balanced_int (ps : Pieces) (bound : Int) (nn : 0 ≤ bound)
    (small : ∀ p ∈ ps, -bound ≤ p.1.sum - p.2.sum ∧ p.1.sum - p.2.sum ≤ bound) :
    ∃ L R : List Int, Oriented ps L R ∧ (L ++ R).Perm (labels ps) ∧
      -bound ≤ L.sum - R.sum ∧ L.sum - R.sum ≤ bound := by
  obtain ⟨L,R,o,p,h⟩ := exists_balanced ps bound.toNat
    (fun a ha => by have := small a ha; omega)
  exact ⟨L,R,o,p,by omega,by omega⟩

/-- A middle list can be inserted without losing any labels. -/
theorem Oriented.perm_middle {ps : Pieces} {L R : List Int}
    (o : Oriented ps L R) (T : List Int) :
    (L ++ T ++ R).Perm (labels ps ++ T) := by
  have swap : (L ++ T ++ R).Perm (L ++ R ++ T) := by
    simpa only [List.append_assoc] using
      (List.Perm.append_left L (List.perm_append_comm (l₁ := T) (l₂ := R)))
  exact swap.trans (List.Perm.append_right T o.perm)

/-- For a middle list of sum t, discrepancy at most 2m+s-|t|
makes both joins of the three lists legal in the band. -/
theorem orient_with_middle (ps : Pieces) (T : List Int) (m s : Int)
    (total : (labels ps).sum + T.sum = s)
    (room : (T.sum.natAbs : Int) ≤ 2*m+s)
    (small : ∀ p ∈ ps, ((p.1.sum - p.2.sum).natAbs : Int) +
      (T.sum.natAbs : Int) ≤ 2*m+s) :
    ∃ L R : List Int, Oriented ps L R ∧ (L ++ T ++ R).Perm (labels ps ++ T) ∧
      L.sum + T.sum + R.sum = s ∧
      (-m ≤ L.sum ∧ L.sum ≤ m+s) ∧
      (-m ≤ L.sum + T.sum ∧ L.sum + T.sum ≤ m+s) := by
  obtain ⟨L,R,o,_,lo,hi⟩ := exists_balanced_int ps (2*m+s-(T.sum.natAbs : Int))
    (by omega) (fun a ha => by have := small a ha; omega)
  have := o.total
  exact ⟨L,R,o,o.perm_middle T,by omega,by omega,by omega⟩

end S475

#print axioms S475.Oriented.perm
#print axioms S475.Oriented.total
#print axioms S475.exists_balanced
#print axioms S475.exists_balanced_int

#print axioms S475.orient_with_middle
