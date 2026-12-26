import Routes11
namespace E552.Reserve
open E552.Defect E552.Network E552.Thin
variable {N x y k g p s q r m : Nat} {G H : Rows}

def cage (G : Rows) (f : Arc → Bool) (x : Nat) :=
  (G x).filter fun z => f (x,z) || f (z,x)

theorem mem_cage {f : Arc → Bool} : y ∈ cage G f x ↔
    y ∈ G x ∧ (f (x,y)=true ∨ f (y,x)=true) := by simp [cage]

theorem cage_simple (sg : Simple N G) (f : Arc → Bool) : Simple N (cage G f) where
  nodup x hx := List.filter_sublist.nodup (sg.nodup x hx)
  bound x hx y hy := sg.bound x hx y (mem_cage.mp hy).1
  loopless x hx h := sg.loopless x hx (mem_cage.mp h).1
  symm x hx y hy := mem_cage.mpr ⟨sg.symm x hx y (mem_cage.mp hy).1, (mem_cage.mp hy).2.symm⟩

private theorem union_size {α : Type} (X : List α) (f g : α → Bool) :
    (X.filter fun i => f i || g i).length ≤
      (X.filter f).length + (X.filter g).length := by
  induction X with
  | nil => simp
  | cons a X ih => cases h : f a <;> cases e : g a <;> simp [h,e] <;> omega

def pairs (N : Nat) : List Arc :=
  (V N).flatMap fun i => (V N).map (fun j => (i,j))

theorem pairs_length (N : Nat) : (pairs N).length=N*N := by
  have eq (L : List Nat) :
      (L.flatMap fun i => (V N).map (fun j => (i,j))).length=L.length*N := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [pairs,eq,List.length_range]

theorem reserve (sg : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    (gk : g≤k) (hq : 0<q) (even : q=2*m) (kr : k≤q*r) (many : N+N+N*N < 2^s) :
    ∃ f : Arc → Bool,
      (∀ x, x<N → (cage G f x).length ≤ 2*(2*r+s)) ∧
      ∀ x, x<N → ∀ y, y<N → 4*q*s ≤ (ends G x y).length →
        s < ((ends G x y).filter fun z => f (mid G x z,z)).length := by
  let out := fun x => (G x).map fun z => (x,z)
  let inc := fun x => (G x).map fun z => (z,x)
  let A := (V N).map out ++ (V N).map inc
  let B := ((pairs N).map fun a => bundle G a.1 a.2).filter fun L => decide (4*q*s ≤ L.length)
  have num : A.length+B.length<2^s := by
    have cap : B.length ≤ N*N := by
      refine Nat.le_trans List.filter_sublist.length_le ?_
      rw [List.length_map,pairs_length]
      exact Nat.le_refl _
    unfold A
    rw [List.length_append,List.length_map,List.length_map,List.length_range]
    omega
  have ha : ∀ L ∈ A, L.Nodup ∧ L.length≤k := by
    intro L hl
    rcases List.mem_append.mp hl with hw|hw
    · obtain ⟨a,aa,rfl⟩ := List.mem_map.mp hw
      have ab := validV N a aa
      exact ⟨map_nd (sg.nodup a ab) (by simp),by unfold out; rw [List.length_map,deg a ab]; exact gk⟩
    · obtain ⟨a,aa,rfl⟩ := List.mem_map.mp hw
      have ab := validV N a aa
      exact ⟨map_nd (sg.nodup a ab) (by simp),by unfold inc; rw [List.length_map,deg a ab]; exact gk⟩
  have hb : ∀ L ∈ B, L.Nodup ∧ L.length≤k ∧ 4*q*s ≤ L.length := by
    intro L hl
    obtain ⟨mem,hh⟩ := List.mem_filter.mp hl
    obtain ⟨a,aa,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,b⟩ := List.mem_flatMap.mp aa
    obtain ⟨j,jb,rfl⟩ := List.mem_map.mp b
    have hj := validV N j jb
    have nd : (ends G i j).Nodup := List.filter_sublist.nodup (sg.nodup j hj)
    have le : (ends G i j).length ≤ (G j).length := List.filter_sublist.length_le
    refine ⟨map_nd nd (by simp),?_,of_decide_eq_true hh⟩
    change (bundle G i j).length ≤ k
    rw [bundle,List.length_map]
    rw [deg j hj] at le
    omega
  obtain ⟨f,h,l⟩ := select A B hq even kr num ha hb
  refine ⟨f,?_,?_⟩
  · intro x hx
    have a := h (out x) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)))
    have b := h (inc x) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)))
    rw [show out x = (G x).map (fun z => (x,z)) from rfl,filter_map] at a
    rw [show inc x = (G x).map (fun z => (z,x)) from rfl,filter_map] at b
    exact Nat.le_trans (union_size (G x) (fun z => f (x,z)) (fun z => f (z,x))) (by omega)
  · intro x hx y hy aligned
    have mem : (x,y) ∈ pairs N := List.mem_flatMap.mpr
      ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩
    have b : bundle G x y ∈ B := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨(x,y),mem,rfl⟩,decide_eq_true (by rw [bundle,List.length_map]; exact aligned)⟩
    have e := l _ b
    rw [bundle,filter_map] at e
    exact e
#print axioms reserve
end E552.Reserve
