import Geom11Count
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


private theorem singleton {x : α} (nd : A.Nodup) (hx : x ∈ A) (n : Nat) :
    S A (fun z => if z ∈ [x] then n else 0) = n := by
  rw [← restrict (by simp : [x].Nodup) nd (by simpa) (fun _ => n),S_const,
    List.length_singleton,Nat.one_mul]

private theorem off_centre (p : Plane q I) (nY : Y.Nodup) (x : α) (f : α → Nat)
    (A : List α) :
    S (part Y (I x)) (fun y => S (part A (fun z => I z y))
      (fun z => if z ∈ [x] then 0 else f z)) ≤ S A f := by
  rw [partWeight]
  refine S_le fun z _ => ?_
  by_cases zx : z=x
  · simp [zx]
  rw [if_neg (by simp [zx])]
  obtain ⟨l,xl,zl⟩ := p.join x z (Ne.symm zx)
  have sub : part (part Y (I x)) (I z) ⊆ [l] := by
    intro y hy
    obtain ⟨m,e⟩ := memPart.mp hy
    exact List.mem_singleton.mpr (p.rect zx e zl (memPart.mp m).2 xl)
  have le : wt (rev I) (part Y (I x)) z ≤ 1 :=
    (ndPart (ndPart nY _) _).length_le_of_subset sub
  simpa using Nat.mul_le_mul_right (f z) le

private theorem through (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    {f : α → Nat} {g : β → Nat} (fc : ∀ z ∈ X, h ≤ wt (rev I) D z + f z)
    {x : α} {y : β} (hy : y ∈ Y) (gy : wt I B y ≤ h+g y)
    (bt : b+t=h*(q+1)) (xy : I x y) :
    wt (rev I) D x ≤ h*h + h + h*g y +
      S (part (B++X) (fun z => I z y)) (fun z => if z ∈ [x] then 0 else f z) := by
  let T := part (B++X) (fun z => I z y)
  have nt : T.Nodup := ndPart s.nd _
  have xt : x ∈ T := memPart.mpr ⟨s.cover _,xy⟩
  have ty : T.length=q+1 := wt_all p s.nd s.cover y
  have join : S T (wt (rev I) D) = b := by
    simpa only [r.lb,if_neg (r.missing hy),Nat.add_zero] using
      project p s.nd s.cover r.gone y
  have charge : S T (fun z => h + if z ∈ [x] then wt (rev I) D x else 0) ≤
      S T (fun z => wt (rev I) D z + (if z ∈ [x] then 0 else f z) +
        (if z ∈ B then h else 0) + (if z ∈ [x] then h else 0)) := by
    refine S_le fun z _ => ?_
    by_cases zx : z ∈ [x]
    · obtain rfl := List.mem_singleton.mp zx
      rw [if_pos zx,if_pos zx,if_pos zx]
      omega
    rw [if_neg zx,if_neg zx,if_neg zx]
    by_cases zb : z ∈ B
    · rw [if_pos zb]; omega
    have l := fc z ((List.mem_append.mp (s.cover z)).resolve_left zb)
    omega
  have cnt : S T (fun z => if z ∈ B then h else 0) = wt I B y * h := by
    have eq : (part T (fun z => z ∈ B)).Perm (part B (fun z => I z y)) :=
      (List.perm_ext_iff_of_nodup (ndPart nt _) (ndPart s.gone _)).mpr
        (fun z => by simp only [T,memPart,s.cover,true_and,and_comm])
    rw [← S_part T (fun z => z ∈ B) (fun _ => h),S_const,eq.length_eq]
    rfl
  rw [S_add,S_const,ty,singleton nt xt,S_add,S_add,S_add,join,cnt,singleton nt xt,
    Nat.mul_comm (q+1),Nat.mul_comm (wt I B y)] at charge
  have le := Nat.mul_le_mul_left h gy
  rw [Nat.mul_add] at le
  unfold T at *
  omega

theorem exposure (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (bt : b+t=h*(q+1)) (x : α) :
    wt (rev I) Y x * wt (rev I) D x ≤ wt (rev I) Y x * (h*h+h) + (h+1)*F := by
  obtain ⟨f,_,sf,fc⟩ := u
  obtain ⟨g,_,sg,gc⟩ := v
  have bound := S_le (C:=part Y (I x)) (fun y hy =>
    through p s r (f:=f) (g:=g) (fun z hz => (fc z hz).2) (memPart.mp hy).1
      (gc y (memPart.mp hy).1).1 bt (memPart.mp hy).2)
  rw [S_const,S_add,S_add,S_const,S_mul] at bound
  have eo := Nat.le_trans (off_centre p r.kept x f (B++X)) sf
  have eg := Nat.le_trans (sMono (ndPart r.kept (I x)) r.nd (fun {_} hz =>
      List.mem_append.mpr (.inr (memPart.mp hz).1)) g) sg
  have eg' := Nat.mul_le_mul_left h eg
  rw [Nat.add_mul h 1,Nat.one_mul]
  change (part Y (I x)).length * wt (rev I) D x ≤ (part Y (I x)).length * (h*h+h)+_
  omega

end Square.Geom
