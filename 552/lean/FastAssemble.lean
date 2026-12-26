import FastRepair

namespace E552.FastBlock
open E552.Defect

variable {N k g a m : Nat} {G R M L : Rows}

private theorem loose (mp : 0<m)
    (large : 1000000*(a+m+1)*m^2 ≤ k) (ga : g=k-a) :
    g≤k ∧ k≤2*g ∧ 100*m≤k ∧ 4*m≤g := by
  have p : 1≤m^2 := Nat.pow_pos mp
  have t := Nat.mul_le_mul_left (1000000*(a+m+1)) p
  rw [Nat.mul_one] at t
  omega

private theorem slack {q b : Nat} (qp : 4≤q) (mg : 4*m≤g)
    (lo : q*g ≤ q*b+g) : g + 2*m ≤ 2*b := by
  have base : 3*g ≤ 4*b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
    have e := Nat.mul_le_mul_right g qp
    have e' := Nat.mul_le_mul_left 4 lo
    rw [Nat.mul_add, Nat.mul_left_comm 4 q, Nat.mul_left_comm 4 q] at e'
    rw [Nat.mul_left_comm q 3]
    have w := Nat.mul_left_comm q 4 g
    rw [w] at e'
    omega
  omega

private theorem combine (s : Simple N G) (sub : ∀ x, x<N → R x ⊆ G x)
    (sm : Simple N M) (inside : ∀ x, x<N → M x ⊆ R x)
    (fresh : ∀ x, x<N → ∀ y ∈ L x, y ∈ R x ∧ y ∉ M x)
    (nl : ∀ x, x<N → (L x).Nodup)
    (len : ∀ x, x<N → (M x).length + (L x).length=m)
    (inj : ∀ x, x<N → ∀ y, y<N → ∀ v, v ∈ L x → v ∈ L y → x=y) :
    ∃ F P : Rows, (∀ x, x<N → F x ⊆ R x) ∧
      (∀ x, x<N → (F x).Nodup) ∧ (∀ x, x<N → (F x).length=m) ∧
      Simple N P ∧ (∀ x, x<N → F x ⊆ P x) ∧ (∀ x, x<N → P x ⊆ G x) ∧
      (∀ x, x<N → (P x).length ≤ m+1) := by
  let F := fun x => M x ++ L x
  let P := fun x => (G x).filter fun y => decide (y ∈ F x ∨ x ∈ F y)
  have mem (x y) : y ∈ P x ↔ y ∈ G x ∧ (y ∈ F x ∨ x ∈ F y) := by simp [P]
  have fs (x) (hx : x<N) : F x ⊆ R x := by
    intro y h
    exact (List.mem_append.mp h).elim (fun e => inside x hx e) (fun e => (fresh x hx y e).1)
  have fl (x) (hx : x<N) : (F x).length=m := by unfold F; rw [List.length_append,len x hx]
  have ps : Simple N P := {
    nodup := fun x hx => List.filter_sublist.nodup (s.nodup x hx)
    bound := fun x hx y hy => s.bound _ hx _ ((mem x y).mp hy).1
    loopless := fun x hx hy => s.loopless x hx ((mem x x).mp hy).1
    symm := fun x hx y hy => (mem y x).mpr
      ⟨s.symm x hx y ((mem x y).mp hy).1,((mem x y).mp hy).2.symm⟩
  }
  refine ⟨F,P,fs,?_,fl,ps,?_,fun _ _ => List.filter_sublist.subset,?_⟩
  · intro x hx
    refine List.nodup_append.mpr ⟨sm.nodup x hx,nl x hx,?_⟩
    intro y hy z hz e
    exact (fresh x hx z hz).2 (e ▸ hy)
  · intro x hx y hy
    exact (mem x y).mpr ⟨sub x hx (fs _ hx hy),Or.inl hy⟩
  · intro x hx
    let T := (V N).filter fun y => decide (x ∈ L y)
    have nT : T.Nodup := List.filter_sublist.nodup List.nodup_range
    have t (y : Nat) : y ∈ T ↔ y<N ∧ x ∈ L y := by simp [T,V]
    have lt : T.length ≤ 1 := by
      by_cases ex : ∃ y, y ∈ T
      · obtain ⟨y,hy⟩ := ex
        have cover : T ⊆ [y] := by
          intro z hz
          exact List.mem_singleton.mpr (inj z ((t z).mp hz).1 y ((t y).mp hy).1 x
            ((t z).mp hz).2 ((t y).mp hy).2)
        exact nT.length_le_of_subset cover
      · have empty : T=[] := by
          apply Classical.byContradiction
          intro ne
          exact ex (List.exists_mem_of_ne_nil _ ne)
        rw [empty,List.length_nil]; decide
    have cover : P x ⊆ F x ++ T := by
      intro y hy
      have yb := ps.bound x hx y hy
      apply List.mem_append.mpr
      rcases ((mem x y).mp hy).2 with e|e
      · exact Or.inl e
      rcases List.mem_append.mp e with my|ly
      · exact Or.inl (List.mem_append.mpr (Or.inl (sm.symm y yb x my)))
      · exact Or.inr ((t y).mpr ⟨yb,ly⟩)
    have sz := (ps.nodup x hx).length_le_of_subset cover
    rw [List.length_append,fl x hx] at sz
    omega


theorem complete_partial (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a) (mp : 0<m)
    (large : 1000000*(a+m+1)*m^2 ≤ k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x) (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → 8*(1000*m)*g ≤ 8*(1000*m)*(R x).length + g)
    (sm : Simple (k^2) M) (inside : ∀ x, x<k^2 → M x ⊆ R x)
    (mu : ∀ x, x<k^2 → (M x).length ≤ m)
    (small : 100*m*((List.range (k^2)).filter fun x => decide ((M x).length<m)).length ≤ k^2) :
    ∃ F P : Rows, (∀ x, x<k^2 → F x ⊆ R x) ∧
      (∀ x, x<k^2 → (F x).Nodup) ∧ (∀ x, x<k^2 → (F x).length=m) ∧
      Simple (k^2) P ∧ (∀ x, x<k^2 → F x ⊆ P x) ∧ (∀ x, x<k^2 → P x ⊆ G x) ∧
      (∀ x, x<k^2 → (P x).length ≤ m+1) := by
  obtain ⟨gk,kg,mk,mg⟩ := loose mp large ga
  let K := fun x => (R x).filter fun y => decide (y ∉ M x)
  have mem (x y) : y ∈ K x ↔ y ∈ R x ∧ y ∉ M x := by simp [K]
  have ks (x) (hx : x<k^2) : K x ⊆ G x := fun y hy => sub x hx ((mem x y).mp hy).1
  have kn (x) (hx : x<k^2) : (K x).Nodup := List.filter_sublist.nodup (nd x hx)
  have kl (x) (hx : x<k^2) : g ≤ 2*(K x).length := by
    have cover : R x ⊆ K x ++ M x := by
      intro y hy
      by_cases e : y ∈ M x
      · exact List.mem_append.mpr (Or.inr e)
      · exact List.mem_append.mpr (Or.inl ((mem x y).mpr ⟨hy,e⟩))
    have sz := (nd x hx).length_le_of_subset cover
    rw [List.length_append] at sz
    have := slack (by omega) mg (lo x hx)
    have := mu x hx
    omega
  obtain ⟨L,sl,nl,len,inj⟩ := repair s u deg gk kg mk ks kn kl mu small
  exact combine s sub sm inside
    (fun x hx y hy => (mem x y).mp (sl x hx hy)) nl len inj

end E552.FastBlock
