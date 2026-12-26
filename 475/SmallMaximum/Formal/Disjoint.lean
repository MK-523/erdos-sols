import Cycles

namespace S475
open List

/-- Distinct minimal zero-sum subsets (up to permutation) are disjoint. -/
def DisjointMinima (U : Word) : Prop :=
  ∀ a b, Pick a U → Pick b U → Minimal a → Minimal b →
    a.Perm b ∨ ∀ x ∈ a, x ∉ b

private theorem pickOfSubset {v U : Word} (nd : v.Nodup)
    (sub : ∀ x ∈ v, x ∈ U) : Pick v U := by
  induction v generalizing U with
  | nil => exact ⟨U,Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨no,nd'⟩ := nodup_cons.mp nd
    have p := perm_cons_erase (sub x (by simp))
    obtain ⟨z,q⟩ := ih (U := U.erase x) nd' (by
      intro y hy
      have g := p.mem_iff.mp (sub y (mem_cons_of_mem x hy))
      rcases mem_cons.mp g with rfl|h
      · contradiction
      · exact h)
    exact ⟨z,(q.cons x).trans p.symm⟩

private theorem pickMove {a b c : Word} (h : Pick a b) (p : b.Perm c) : Pick a c := by
  obtain ⟨rest,r⟩ := h
  exact ⟨rest,r.trans p⟩

private theorem moveFromRest {a b c U : Word} (h : Pick a c)
    (p : (b ++ c).Perm U) : Pick a U := by
  obtain ⟨rest,r⟩ := h
  refine ⟨rest ++ b,?_⟩
  rw [← append_assoc]
  exact ((r.append_right b).trans perm_append_comm).trans p

private theorem nonposSum (U : Word) (h : ∀ x ∈ U, x ≤ 0) : U.sum ≤ 0 := by
  induction U with
  | nil => simp
  | cons a b ih =>
    have := h a (by simp)
    have t := ih (fun x hx => h x (mem_cons_of_mem a hx))
    rw [sum_cons]
    omega

private theorem takePositive {v : Word} (n : v ≠ []) (z : v.sum = 0)
    (nz : 0 ∉ v) : ∃ x ∈ v, 0 < x := by
  apply Classical.byContradiction
  intro fail
  have le : ∀ x ∈ v, x ≤ 0 :=
    fun x h => Int.le_of_not_gt (fun e => fail ⟨x,h,e⟩)
  cases v with
  | nil => contradiction
  | cons y ys =>
    have h := le y (by simp)
    have f := nonposSum ys (fun x hx => le x (mem_cons_of_mem y hx))
    have g : y ≠ 0 := fun e => nz (by simp [e])
    rw [sum_cons] at z
    omega

theorem obtainCycles (U : Word) (nd : U.Nodup) (nz : 0 ∉ U)
    (dis : DisjointMinima U) :
    ∃ ps T, (labels ps ++ T).Perm U ∧ CycleData ps ∧ Covers ps T := by
  by_cases someCycle : ∃ v, Pick v U ∧ Minimal v
  · obtain ⟨v,⟨R,p⟩,m⟩ := someCycle
    have rn := (nodup_append.mp (p.nodup_iff.mpr nd)).2.1
    have vn : 0 ∉ v := fun h => nz (p.mem_iff.mp (mem_append.mpr (.inl h)))
    have rz : 0 ∉ R := fun h => nz (p.mem_iff.mp (mem_append.mpr (.inr h)))
    have rd : DisjointMinima R :=
      fun a b ha hb => dis a b (moveFromRest ha p) (moveFromRest hb p)
    obtain ⟨ps,T,q,data,cover⟩ := obtainCycles R rn rz rd
    obtain ⟨x,hx,pos⟩ := takePositive m.1 m.2.1 vn
    have e := perm_cons_erase hx
    let c : Word × Word := ([x], v.erase x)
    have pc : v.Perm (c.1 ++ c.2) := e
    have packing : (labels (c :: ps) ++ T).Perm U := by
      change ((c.1 ++ c.2) ++ labels ps ++ T).Perm U
      rw [append_assoc]
      exact (pc.symm.append q).trans p
    refine ⟨c :: ps,T,packing,?_,?_⟩
    · intro d hd
      rcases mem_cons.mp hd with rfl|h
      · have sum := permSum e
        rw [m.2.1,sum_cons] at sum
        exact ⟨x,pos,rfl,by change (v.erase x).sum = -x; omega⟩
      · exact data _ h
    · intro w hw mw
      have pick := pickMove hw packing
      rcases dis w v pick ⟨R,p⟩ mw m with eq|ne
      · exact ⟨c,by simp,eq.trans pc⟩
      have nw : w.Nodup := by
        obtain ⟨z,h⟩ := pick
        exact (nodup_append.mp (h.nodup_iff.mpr nd)).1
      have sub : Pick w R := by
        apply pickOfSubset nw
        intro i hi
        exact (mem_append.mp (p.mem_iff.mpr (member pick hi))).resolve_left (ne i hi)
      obtain ⟨d,hd,wd⟩ := cover w (pickMove sub q.symm) mw
      exact ⟨d,mem_cons_of_mem c hd,wd⟩
  · refine ⟨[],U,Perm.refl _,?_,?_⟩
    · intro c h
      contradiction
    · intro v h mv
      exact False.elim (someCycle ⟨v,h,mv⟩)
termination_by U.length
decreasing_by
  have len := p.length_eq
  rw [length_append] at len
  have := length_pos_iff.mpr m.1
  omega

/-- Intrinsic statement. No ordering, decomposition, or inactive middle
is required in the input. The path visits zero exactly at the start. -/
theorem disjoint_minima_solved (U : List Int) (m s : Int)
    (hm : 0 < m) (hs : 0 < s) (sum : U.sum = s) (nd : U.Nodup)
    (nz : 0 ∉ U) (bounds : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (dis : DisjointMinima U) :
    ∃ w : List Int, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧
      ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s := by
  obtain ⟨ps,T,p,d,c⟩ := obtainCycles U nd nz dis
  exact disjointCycles U ps T m s hm hs sum nd bounds p d c

#print axioms disjoint_minima_solved

end S475

