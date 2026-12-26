import Ramsey

namespace E552.Gap
variable {α : Type}

theorem realize (L : List α) (z : α) (R : α → α → Prop)
    (n d : Nat) (order : L.length = n+d)
    (nd : L.Nodup)
    (irr : ∀ x ∈ L, ¬ R x x)
    (sym : ∀ x ∈ L, ∀ y ∈ L, R x y → R y x)
    (uniq : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      ∀ a ∈ L, ∀ b ∈ L, R x a → R y a → R x b → R y b → a = b)
    (deg : ∀ x ∈ L, ∃ W : List α, W.Nodup ∧ W.length = d ∧
      ∀ y ∈ W, y ∈ L ∧ R x y) : ¬ Forces (n+d) n := by
  let f (i : Nat) := L[i]?.getD z
  have get : ∀ i, ∀ hi : i < L.length, f i = L[i] := by
    intro i hi
    simp [f, List.getElem?_eq_getElem hi]
  have mem : ∀ i, i < n+d → f i ∈ L := by
    intro i hi
    have h : i < L.length := by omega
    rw [get i h]
    exact List.getElem_mem h
  have lt : ∀ i j, i < n+d → j < n+d → i < j → f i ≠ f j := by
    intro i j hi hj ij
    rw [get i (by omega),get j (by omega)]
    exact List.pairwise_iff_getElem.mp nd i j _ _ ij
  have inj : ∀ i j, i < n+d → j < n+d → i ≠ j → f i ≠ f j := by
    intro i j hi hj ne
    by_cases h : i < j
    · exact lt _ _ hi hj h
    · exact (lt j i hj hi (by omega)).symm
  intro forces
  rcases forces (fun i j => R (f i) (f j))
      (fun i hi => irr _ (mem i hi))
      (fun i hi j hj => sym _ (mem i hi) _ (mem j hj)) with bad | star
  · obtain ⟨x,a,y,b,hx,ha,hy,hb,dis,xa,ay,yb,bx⟩ := bad
    have hxy : x ≠ y := fun eq => (List.nodup_cons.mp dis).1 (by simp [eq])
    have hab : a ≠ b := fun eq =>
      (List.nodup_cons.mp (List.nodup_cons.mp dis).2).1 (by simp [eq])
    exact inj a b ha hb hab (uniq _ (mem x hx) _ (mem y hy) (inj x y hx hy hxy)
      _ (mem a ha) _ (mem b hb) xa (sym _ (mem a ha) _ (mem y hy) ay)
      (sym _ (mem b hb) _ (mem x hx) bx) yb)
  · obtain ⟨x,hx,B,bl,bn,bc⟩ := star
    obtain ⟨W,wn,wl,wc⟩ := deg _ (mem x hx)
    have no : f x ∉ W := fun h => irr _ (mem x hx) (wc _ h).2
    have un : ((f x :: W) ++ B.map f).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨no,wn⟩,?_,?_⟩
      · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
          (fun {a b} ma mb ne => inj a b (bc a ma).1 (bc b mb).1 ne) bn)
      · intro a ma b mb eq
        obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mb
        subst a
        rcases List.mem_cons.mp ma with e | mw
        · exact inj j x (bc j mj).1 hx (bc j mj).2.1 e
        · exact (bc j mj).2.2 (wc _ mw).2
    have sub : ((f x :: W) ++ B.map f) ⊆ L := by
      intro a ma
      rcases List.mem_append.mp ma with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact mem x hx
        · exact (wc _ h).1
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact mem j (bc j hj).1
    have len := un.length_le_of_subset sub
    rw [List.length_append, List.length_cons, List.length_map, wl, bl] at len
    omega
end E552.Gap
