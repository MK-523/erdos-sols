import Pins

namespace E552.Ball
open E552.Defect

/-- An unordered edge is stored once, with its smaller endpoint first. -/
def edges (N : Nat) (G : Rows) : List (Nat × Nat) :=
  (V N).flatMap fun x => ((G x).filter fun y => decide (x<y)).map fun y => (x,y)

theorem mem {N x y : Nat} {G : Rows} :
    (x,y) ∈ edges N G ↔ x<N ∧ y ∈ G x ∧ x<y := by
  rw [edges,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
    change (a,b) = (x,y) at eq
    injection eq with ex ey
    subst a
    subst b
    exact ⟨List.mem_range.mp ha,(List.mem_filter.mp hb).1,
      of_decide_eq_true (List.mem_filter.mp hb).2⟩
  · rintro ⟨xb,h,xy⟩
    exact ⟨x,List.mem_range.mpr xb,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨h,decide_eq_true xy⟩,rfl⟩⟩

theorem nd {N : Nat} {G : Rows} (s : Simple N G) : (edges N G).Nodup := by
  rw [edges,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro x hx
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne e => hne (Prod.mk.inj e).2)
      (List.filter_sublist.nodup (s.nodup x (List.mem_range.mp hx)))
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro x y hxy a ha b hb e
    obtain ⟨v,_,ev⟩ := List.mem_map.mp ha
    obtain ⟨w,_,ew⟩ := List.mem_map.mp hb
    exact hxy (Prod.mk.inj (ev.trans (e.trans ew.symm))).1

theorem twice {N : Nat} {G : Rows} (s : Simple N G) :
    2*(edges N G).length=Reg.Vol N G := by
  let f := fun x y => if y ∈ G x ∧ x<y then 1 else 0
  have row (x) (hx : x<N) :
      ((G x).filter fun y => decide (x<y)).length = S (V N) (f x) := by
    have e := S_filter (G x) (fun y => decide (x<y)) (fun _ => 1)
    rw [S_const,Nat.mul_one,row_sum s hx] at e
    rw [e]
    refine S_eq fun y _ => ?_
    by_cases m : y ∈ G x <;> simp [f,m]
  have eq : (edges N G).length = S (V N) (fun x => S (V N) (f x)) := by
    rw [edges,List.length_flatMap]
    simp only [List.length_map]
    exact S_eq fun x hx => row x (List.mem_range.mp hx)
  rw [eq,Nat.two_mul]
  conv => lhs; rhs; rw [S_swap (V N) (V N) f]
  rw [← S_add]
  refine S_eq fun x hx => ?_
  have xb := List.mem_range.mp hx
  rw [← hits_all s xb,hits_eq,← S_add]
  refine S_eq fun y hy => ?_
  have yb := List.mem_range.mp hy
  have rev : x ∈ G y ↔ y ∈ G x := ⟨s.symm y yb x,s.symm x xb y⟩
  by_cases h : y ∈ G x
  · have ne : x≠y := fun e => s.loopless x xb (e.symm ▸ h)
    simp only [f,rev,h,true_and,if_true]
    split <;> split <;> omega
  · simp [f,rev,h]

theorem dist {N : Nat} {G H : Rows} (s : Simple N G) (h : Simple N H) :
    2*((edges N G).filter fun e => decide (e ∉ edges N H)).length=Reg.diff N G H := by
  have sm : Simple N (Pres.Minus G H) := by
    constructor
    · intro x hx
      exact List.filter_sublist.nodup (s.nodup x hx)
    · exact fun x hx y hy => s.bound x hx y (Pres.minus_mem.mp hy).1
    · exact fun x hx e => s.loopless x hx (Pres.minus_mem.mp e).1
    · intro x hx y hy
      obtain ⟨xy,no⟩ := Pres.minus_mem.mp hy
      exact Pres.minus_mem.mpr ⟨s.symm x hx y xy,fun e => no (h.symm y (s.bound x hx y xy) x e)⟩
  have pe : ((edges N G).filter fun e => decide (e ∉ edges N H)).Perm
      (edges N (Pres.Minus G H)) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (nd s)) (nd sm)).mpr
    rintro ⟨x,y⟩
    rw [List.mem_filter,decide_eq_true_eq,mem,mem,mem,Pres.minus_mem]
    constructor
    · rintro ⟨⟨xb,gy,xy⟩,no⟩
      exact ⟨xb,⟨gy,fun hy => no ⟨xb,hy,xy⟩⟩,xy⟩
    · rintro ⟨xb,⟨gy,no⟩,xy⟩
      exact ⟨⟨xb,gy,xy⟩,fun e => no e.2.1⟩
  rw [pe.length_eq,twice sm]
  rfl

#print axioms mem
#print axioms nd
#print axioms twice
#print axioms dist
end E552.Ball
