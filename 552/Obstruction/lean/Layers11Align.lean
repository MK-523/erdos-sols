import Layers11Round
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}


private theorem alignPair {A B : Type} (f : A → A) (g : B → B) (default : B)
    (fi : ∀ x, f (f x)=x) (gi : ∀ x, g (g x)=x)
    (fm : ∀ x, f x≠x) (gm : ∀ x, g x≠x)
    (L : List A) (R : List B) (nl : L.Nodup) (nr : R.Nodup)
    (cl : ∀ a ∈ L, f a ∈ L) (cr : ∀ b ∈ R, g b ∈ R) (sz : L.length=R.length) :
    ∃ e : A → B, ∀ x ∈ L, e x ∈ R ∧ e (f x)=g (e x) ∧
      ∀ y ∈ L, e x=e y → x=y := by
  classical
  by_cases emp : L=[]
  · exact ⟨fun _ => default,by simp [emp]⟩
  obtain ⟨a,ha⟩ := L.exists_mem_of_ne_nil emp
  have non : R ≠ [] := by
    have := List.length_pos_of_mem ha
    intro h; rw [h,List.length_nil] at sz; omega
  obtain ⟨b,hb⟩ := R.exists_mem_of_ne_nil non
  let U := (L.erase a).erase (f a)
  let V := (R.erase b).erase (g b)
  have mu (x) : x∈U ↔ x≠f a ∧ x≠a ∧ x∈L := by
    unfold U; rw [(nl.erase a).mem_erase_iff,nl.mem_erase_iff]
  have mv (x) : x∈V ↔ x≠g b ∧ x≠b ∧ x∈R := by
    unfold V; rw [(nr.erase b).mem_erase_iff,nr.mem_erase_iff]
  have cu (x) (h : x∈U) : f x∈U := by
    obtain ⟨z,y,l⟩ := (mu _).mp h
    exact (mu _).mpr ⟨fun e => y ((fi x).symm.trans ((congrArg f e).trans (fi a))),
      fun e => z ((fi x).symm.trans (congrArg f e)),cl x l⟩
  have cv (x) (h : x∈V) : g x∈V := by
    obtain ⟨z,y,l⟩ := (mv _).mp h
    exact (mv _).mpr ⟨fun e => y ((gi x).symm.trans ((congrArg g e).trans (gi b))),
      fun e => z ((gi x).symm.trans (congrArg g e)),cr x l⟩
  have lu : U.length=L.length-2 := by
    unfold U
    rw [List.length_erase_of_mem (nl.mem_erase_iff.mpr ⟨fm a,cl a ha⟩),
      List.length_erase_of_mem ha]; omega
  have lv : V.length=R.length-2 := by
    unfold V
    rw [List.length_erase_of_mem (nr.mem_erase_iff.mpr ⟨gm b,cr b hb⟩),
      List.length_erase_of_mem hb]; omega
  obtain ⟨e,he⟩ := alignPair f g default fi gi fm gm U V ((nl.erase _).erase _)
    ((nr.erase _).erase _) cu cv (by omega)
  let p := fun x => if x=a then b else if x=f a then g b else e x
  have pa : p a=b := by simp [p]
  have pf : p (f a)=g b := by simp [p,fm]
  have po (x) (hx : x∈U) : p x=e x := by
    obtain ⟨z,y,_⟩ := (mu x).mp hx
    simp [p,z,y]
  have pe (x) (hx : x∈L) : p x∈R ∧ p (f x)=g (p x) := by
    by_cases h : x=a
    · subst x; rw [pa,pf]; exact ⟨hb,rfl⟩
    by_cases z : x=f a
    · subst x; rw [pf,fi,pa,gi]; exact ⟨cr _ hb,rfl⟩
    have u := (mu _).mpr ⟨z,h,hx⟩
    rw [po _ u,po _ (cu _ u)]
    exact ⟨((mv _).mp (he _ u).1).2.2,(he _ u).2.1⟩
  have pi (x) (hx : x∈L) : p x=b → x=a := by
    by_cases h : x=a
    · exact fun _ => h
    by_cases z : x=f a
    · subst x; rw [pf]; exact fun t => False.elim (gm _ t)
    have u := (mu _).mpr ⟨z,h,hx⟩
    rw [po _ u]
    exact fun t => False.elim (((mv _).mp (he _ u).1).2.1 t)
  have pj (x) (hx : x∈L) (h : p x=g b) : x=f a := by
    have z := (pe x hx).2
    rw [h,gi] at z
    exact (fi _).symm.trans (congrArg f (pi _ (cl _ hx) z))
  refine ⟨p,fun x hx => ⟨(pe _ hx).1,(pe _ hx).2,?_⟩⟩
  intro y hy eq
  by_cases xa : x=a
  · subst x; exact (pi _ hy (eq.symm.trans pa)).symm
  by_cases xf : x=f a
  · subst x; exact (pj _ hy (eq.symm.trans pf)).symm
  have xu := (mu _).mpr ⟨xf,xa,hx⟩
  have yu := (mu y).mpr ⟨fun h => xf (pj _ hx (eq.trans (h.symm ▸ pf))),
    fun h => xa (pi _ hx (eq.trans (h.symm ▸ pa))),hy⟩
  rw [po _ xu,po _ yu] at eq
  exact (he _ xu).2.2 _ yu eq
termination_by L.length
decreasing_by
  have := List.length_pos_of_mem ha
  change U.length < L.length
  omega

theorem alignment {A B : Type} (f : A → A) (g : B → B) (default : B)
    (fi : ∀ x, f (f x)=x) (gi : ∀ x, g (g x)=x)
    (fm : ∀ x, f x≠x) (gm : ∀ x, g x≠x)
    (a : Size (fun _ : A => True) n) (b : Size (fun _ : B => True) n) :
    ∃ (e : A → B) (u : B → A), Inj e ∧ (∀ x, e (f x)=g (e x)) ∧ ∀ y, e (u y)=y := by
  have ae := a
  obtain ⟨L,nl,ll,ml⟩ := a
  obtain ⟨R,nr,lr,mr⟩ := b
  have al (x) := (ml x).mpr trivial
  obtain ⟨e,he⟩ := alignPair f g default fi gi fm gm L R nl nr (fun _ _ => al _)
    (fun _ _ => (mr _).mpr trivial) (ll.trans lr.symm)
  have inj : Inj e := fun x y => (he x (al x)).2.2 y (al y)
  have onto : ∀ y, ∃ x, e x=y := fun y =>
    (ae.range inj).full ⟨R,nr,lr,mr⟩ (fun _ _ => trivial) y trivial
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice onto
  exact ⟨e,u,inj,fun x => (he _ (al x)).2.1,hu⟩

end Square.Layers
