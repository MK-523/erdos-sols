import Star11Rows
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}


/-- Finite symbols in the round-robin construction, with none as infinity. -/
def flip (i x : Fin n) : Fin n := i+i-x

private theorem modTwo {a : Nat} (h : a<2*n) :
    (a%n=a ∧ a<n) ∨ (a%n=a-n ∧ n≤a) := by
  by_cases l : a<n
  · exact .inl ⟨Nat.mod_eq_of_lt l,l⟩
  · have le : n≤a := by omega
    exact .inr ⟨(Nat.mod_eq_sub_mod le).trans (Nat.mod_eq_of_lt (by omega)),le⟩

private theorem mid (i x : Fin n) :
    x.val+(flip i x).val=(i+i).val ∨ x.val+(flip i x).val=n+(i+i).val := by
  change x.val+((i+i)-x).val=_ ∨ x.val+((i+i)-x).val=_
  rw [Fin.sub_def]
  have bd := (i+i).isLt
  have z := modTwo (n:=n) (a:=n-x.val+(i+i).val) (by omega)
  dsimp only
  omega

theorem doubleInj (odd : ∃ w, n=2*w+1) {i j : Fin n} (eq : i+i=j+j) : i=j := by
  obtain ⟨w,e⟩ := odd
  have z := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_add] at z
  have a := modTwo (n:=n) (a:=i.val+i.val) (by omega)
  have b := modTwo (n:=n) (a:=j.val+j.val) (by omega)
  omega

theorem flipBack (i x : Fin n) : flip i (flip i x)=x := by
  have a := mid i x
  have b := mid i (flip i x)
  omega

theorem atCenter (i : Fin n) : flip i i=i := by
  have a := mid i i
  have b := modTwo (n:=n) (a:=i.val+i.val) (by omega)
  rw [Fin.val_add] at a
  omega

theorem flipInj (odd : ∃ w, n=2*w+1) {i j x : Fin n} (eq : flip i x=flip j x) : i=j := by
  have a := mid i x
  have b := mid j x
  have bi := (i+i).isLt
  have bj := (j+j).isLt
  rw [eq] at a
  apply doubleInj odd
  apply Fin.ext
  have uni {r s t k : Nat} (lr : r<k) (ls : s<k)
      (a : t=r ∨ t=k+r) (b : t=s ∨ t=k+s) : r=s := by omega
  exact uni bi bj a b

def round (i : Fin n) : Option (Fin n) → Option (Fin n)
  | none => some i
  | some x => if x=i then none else some (flip i x)

theorem roundInv (i : Fin n) (x : Option (Fin n)) : round i (round i x)=x := by
  cases x with
  | none => simp [round]
  | some x =>
    by_cases e : x=i
    · simp [round,e]
    have ne : flip i x≠i := by
      intro eq
      apply e
      rw [←flipBack i x,eq,atCenter]
    simp [round,e,ne,flipBack]

theorem roundMove (odd : ∃ w, n=2*w+1) (i : Fin n) (x : Option (Fin n)) :
    round i x≠x := by
  cases x with
  | none => simp [round]
  | some x =>
    by_cases e : x=i
    · simp [round,e]
    have ne : flip i x≠x := fun f => e (flipInj odd ((atCenter x).trans f.symm))
    simp [round,e,ne]

theorem roundInj (odd : ∃ w, n=2*w+1) {i j : Fin n} (x : Option (Fin n))
    (eq : round i x=round j x) : i=j := by
  cases x with
  | none => exact Option.some.inj eq
  | some x =>
    simp only [round] at eq
    split at eq <;> split at eq
    · exact ‹x=i›.symm.trans ‹x=j›
    · cases eq
    · cases eq
    · exact flipInj odd (Option.some.inj eq)

theorem fins (n : Nat) : Size (fun _ : Fin n => True) n :=
  ⟨List.finRange n,List.nodup_finRange n,List.length_finRange,
    fun x => iff_true_intro (List.mem_finRange x)⟩

end Square.Layers
