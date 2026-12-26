import General11Rows
namespace Square.Star
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General
variable {K : Type} [CharTwoField K] {q c m : Nat} {M : Plan K q c m}


section
variable {A : Type}

/-- A fixed-point-free involution admits an edge-disjoint partner on
any finite invariant set of size at least four. On enlarging the set by
a pair x,y, replace an existing pair u,v by x,u and y,v. -/
private theorem swapPairs (f : A → A) (inv : ∀ x, f (f x)=x) (move : ∀ x, f x≠x)
    (L : List A) (nd : L.Nodup) (closed : ∀ x ∈ L, f x∈L) :
    ∃ g : A → A, ∀ x ∈ L, g x∈L ∧ g (g x)=x ∧ g x≠x ∧ (2<L.length → g x≠f x) := by
  classical
  by_cases small : L.length≤2
  · exact ⟨f,fun x h => ⟨closed x h,inv x,move x,fun t => by omega⟩⟩
  obtain ⟨x,hx⟩ := L.exists_mem_of_ne_nil (by intro h; simp [h] at small)
  let y := f x
  have hy : y∈L := closed x hx
  have yx : y≠x := move _
  have fy : f y=x := inv x
  let D := (L.erase x).erase y
  have ndD : D.Nodup := (nd.erase x).erase y
  have mem (a : A) : a∈D ↔ a≠y ∧ a≠x ∧ a∈L := by
    rw [show D=(L.erase x).erase y from rfl,(nd.erase x).mem_erase_iff,nd.mem_erase_iff]
  have len : D.length+2=L.length := by
    unfold D
    rw [List.length_erase_of_mem (nd.mem_erase_iff.mpr ⟨yx,hy⟩),
      List.length_erase_of_mem hx]
    omega
  have cl (a : A) (ha : a∈D) : f a∈D := by
    obtain ⟨ay,ax,al⟩ := (mem a).mp ha
    exact (mem _).mpr ⟨fun eq => ax ((inv a).symm.trans ((congrArg f eq).trans fy)),
      fun eq => ay ((inv a).symm.trans (congrArg f eq)),closed a al⟩
  obtain ⟨g,hg⟩ := swapPairs f inv move D ndD cl
  obtain ⟨u,hu⟩ := D.exists_mem_of_ne_nil (by intro h; rw [h,List.length_nil] at len; omega)
  let v := g u
  have hv : v∈D := (hg _ hu).1
  have gv : g v=u := (hg _ hu).2.1
  have vu : v≠u := (hg _ hu).2.2.1
  obtain ⟨uy,ux,ul⟩ := (mem u).mp hu
  obtain ⟨vy,vx,vl⟩ := (mem v).mp hv
  let p := fun z => if z=x then u else if z=u then x else if z=y then v else
    if z=v then y else g z
  have px : p x=u := by simp [p]
  have pu : p u=x := by simp [p,ux]
  have py : p y=v := by simp [p,yx,Ne.symm uy]
  have pv : p v=y := by simp [p,vx,vu,vy]
  refine ⟨p,?_⟩
  intro z hz
  by_cases zx : z=x
  · subst z; rw [px,pu]; exact ⟨ul,rfl,ux,fun _ => uy⟩
  by_cases zy : z=y
  · subst z; rw [py,pv,fy]; exact ⟨vl,rfl,vy,fun _ => vx⟩
  by_cases zu : z=u
  · subst z; rw [pu,px]
    exact ⟨hx,rfl,Ne.symm ux,fun _ eq => ((mem _).mp (cl _ hu)).2.1 eq.symm⟩
  by_cases zv : z=v
  · subst z; rw [pv,py]
    exact ⟨hy,rfl,Ne.symm vy,fun _ eq => ((mem _).mp (cl _ hv)).1 eq.symm⟩
  have zd := (mem z).mpr ⟨zy,zx,hz⟩
  obtain ⟨hgz,ig,ng,dg⟩ := hg _ zd
  obtain ⟨gy,gx,gl⟩ := (mem _).mp hgz
  have gu : g z≠u := fun e => zv (ig.symm.trans (congrArg g e))
  have gv' : g z≠v := fun e => zu (ig.symm.trans ((congrArg g e).trans gv))
  have pz : p z=g z := by simp [p,zx,zu,zy,zv]
  have pg : p (g z)=g (g z) := by simp [p,gx,gu,gy,gv']
  rw [pz,pg]
  have many : 2<D.length :=
    (show [z,u,v].Nodup by simp [zu,zv,Ne.symm vu]).length_le_of_subset
      (by simp [List.subset_def,zd,hu,hv])
  exact ⟨gl,ig,ng,fun _ => dg many⟩
termination_by L.length
decreasing_by change D.length < L.length; omega
end

structure Match (M : Plan K q c m) where
  mate : Axis M → Axis M
  invol : ∀ a, mate (mate a)=a
  moved : ∀ a, mate a≠a
  diff : ∀ a, mate a≠shift a

theorem matching (M : Plan K q c m) (room : 4≤q-2*c) : Nonempty (Match M) := by
  obtain ⟨L,nd,len,mem⟩ := axisCount M
  have all (a) := (mem a).mpr trivial
  have inv (a : Axis M) : shift (shift a)=a := Subtype.ext (plusOne _)
  obtain ⟨g,h⟩ := swapPairs shift inv moved L nd (fun _ _ => all _)
  exact ⟨⟨g,fun a => (h _ (all a)).2.1,fun a => (h _ (all a)).2.2.1,
    fun a => (h _ (all a)).2.2.2 (by omega)⟩⟩

end Square.Star
