import Marks

namespace S475
open List Marks

variable {m s a : Int} {U W : Word}

theorem singletonExc (s : Int) (nd : W.Nodup) : Exc (fun x => x = s) W := by
  intro two
  match W with
  | [] | [_] | _::_::_::_ => simp at two
  | [x,y] =>
    by_cases h : x = s
    · exact ⟨y,by simp,fun g => (nodup_cons.mp nd).1 (by simp [g,h])⟩
    exact ⟨x,by simp,h⟩

theorem freeNonzero (f : Free W) {a : Int} (ha : a ∈ W) : a ≠ 0 := by
  intro zero
  have pick : Pick [a] W := ⟨W.erase a, (perm_cons_erase ha).symm⟩
  have := f [a] pick (by simp [zero])
  contradiction

/-- A single mark at s can always be avoided when the destination is at
least s−m and distinct from s. No zero-sum restriction is needed here. -/
theorem singletonMark (hm : 0 ≤ m) (hs : 0 < s)
    (labels : ∀ x ∈ W, (-m-s ≤ x ∧ x ≤ m) ∧ x ≠ 0)
    (nd : W.Nodup) (room : s-m ≤ W.sum ∧ W.sum ≤ m+s) (dest : W.sum ≠ s) :
    ∃ w : Word, w.Perm W ∧
      ∀ z ∈ w.scanl (· + ·) 0, (-m ≤ z ∧ z ≤ m+s) ∧ z ≠ s := by
  have h : Setup m s m (fun x => x = s) :=
    ⟨by omega,hm,Int.le_refl _,fun _ _ a b _ _ => a.trans b.symm,
     fun _ e => Int.le_of_eq e,by omega⟩
  have endW : Good m s (fun x => x = s) W.sum := ⟨by omega,dest⟩
  by_cases pos : 0 < W.sum
  · exact h.solve labels nd pos endW (singletonExc s nd)
  by_cases large : ∃ B ∈ W, B < -m
  · obtain ⟨B,hB,big⟩ := large
    have bounds := labels B hB
    have eqn := removed hB
    -- Since W.sum ≥ s−m, deleting any label below −m puts us strictly above s.
    have g : Good m s (fun x => x = s) (W.erase B).sum := ⟨by omega,by omega⟩
    have r := h.solve (W:=W.erase B) (fun x hx => labels x (mem_of_mem_erase hx))
      (nd.erase B) (by omega) g (singletonExc s (nd.erase B))
    exact (r.step (x:=B) (by rwa [← eqn])).move (perm_cons_erase hB).symm
  have small (x : Int) (hx : x ∈ W) : (-m ≤ x ∧ x ≤ m) ∧ x ≠ 0 := by
    have low : ¬ x < -m := fun b => large ⟨x,hx,b⟩
    have := labels x hx
    omega
  exact h.smallPath small nd endW (singletonExc s nd)

/-- The common-label theorem when the distinguished label has magnitude ≤ m.
The distinguished label may be placed last. -/
theorem commonSmall (hm : 0 ≤ m) (hs : 0 < s)
    (total : U.sum = s) (labels : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (nd : U.Nodup) (ha : a ∈ U) (nz : a ≠ 0) (small : -m ≤ a)
    (f : Free (U.erase a)) :
    ∃ w : Word, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧
      ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s := by
  have eqn := removed ha
  have bound := labels a ha
  obtain ⟨w,p,safe⟩ := singletonMark hm hs (W:=U.erase a)
    (fun x hx => ⟨labels x (mem_of_mem_erase hx),freeNonzero f hx⟩)
    (nd.erase a) (by omega) (by omega)
  have fold (l : Word) (i : Int) : l.foldl (· + ·) i = i + l.sum := by
    induction l generalizing i with
    | nil => simp
    | cons x l ih => rw [foldl_cons,ih,sum_cons,Int.add_assoc]
  have scan : (w ++ [a]).scanl (· + ·) 0 = w.scanl (· + ·) 0 ++ [s] := by
    rw [scanl_append,fold,permSum p]
    simp [show (U.erase a).sum + a = s by omega]
  have perm : (w ++ [a]).Perm U := perm_middle.trans (by
    rw [append_nil]; exact (p.cons a).trans (perm_cons_erase ha).symm)
  refine ⟨w ++ [a],perm,(permSum perm).trans total,?_,?_⟩
  · rw [scan,nodup_append]
    refine ⟨scanSimple 0 (fun v hv => f v (pickInside hv p)),by simp,?_⟩
    intro x hx y hy
    rw [mem_singleton] at hy
    exact hy.symm ▸ (safe x hx).2
  rw [scan]
  intro z hz
  rcases mem_append.mp hz with h|h
  · exact (safe z h).1
  rw [mem_singleton] at h
  omega

#print axioms singletonMark
#print axioms commonSmall
end S475
