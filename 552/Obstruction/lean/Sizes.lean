import PBase
namespace Square
variable {α β V : Type} {n k : Nat} {A : α → Prop} {B : β → Prop}

theorem Size.full {p q : α → Prop} (s : Size p n) (t : Size q n)
    (inc : ∀ x, p x → q x) : ∀ x, q x → p x := by
  obtain ⟨l,nd,ll,ml⟩ := s
  obtain ⟨r,_,lr,mr⟩ := t
  intro x h
  apply Classical.byContradiction
  intro no
  have u : (x::l).Nodup := List.nodup_cons.mpr ⟨fun e => no ((ml x).mp e),nd⟩
  have sub : x::l ⊆ r := by
    intro a ha
    apply (mr _).mpr
    rcases List.mem_cons.mp ha with eq|m
    · exact eq.symm ▸ h
    · exact inc _ ((ml _).mp m)
  have := u.length_le_of_subset sub
  rw [List.length_cons] at this
  omega

theorem Size.image (s : Size A n) (f : α → β)
    (fi : ∀ x, A x → ∀ y, A y → f x = f y → x = y) :
    Size (fun y => ∃ x, A x ∧ f x = y) n := by
  obtain ⟨l,nd,ll,ml⟩ := s
  refine ⟨l.map f,?_,by simp [ll],?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun {x y} hx hy ne e => ne (fi x ((ml x).mp hx) y ((ml y).mp hy) e)) nd
  · intro y
    simp only [List.mem_map,ml]


theorem Size.unique {m : Nat} (hn : Size A n) (hm : Size A m) : n = m := by
  obtain ⟨l,nd,ll,ml⟩ := hn
  obtain ⟨r,nr,lr,mr⟩ := hm
  have p := (List.perm_ext_iff_of_nodup nd nr).mpr (fun a => (ml a).trans (mr a).symm)
  exact ll.symm.trans (p.length_eq.trans lr)

theorem Size.outside {m : Nat} (tot : Size (fun _ : α => True) (m+n))
    (small : Size A m) : Size (fun x => ¬ A x) n := by
  classical
  obtain ⟨l,nd,ll,ml⟩ := tot
  let s := l.filter (fun x => decide (¬ A x))
  have ms (x) : x ∈ s ↔ ¬ A x := by simp [s,ml]
  have ns : s.Nodup := List.filter_sublist.nodup nd
  obtain ⟨r,nr,lr,mr⟩ := small
  have nu : (r++s).Nodup := List.nodup_append.mpr ⟨nr,ns,by
    intro a ha b hb e
    subst b
    exact (ms a).mp hb ((mr a).mp ha)⟩
  have perm := (List.perm_ext_iff_of_nodup nu nd).mpr (by
    intro a
    simp only [List.mem_append,mr,ms,ml,iff_true]
    exact Classical.em _)
  have eq := perm.length_eq
  rw [List.length_append] at eq
  exact ⟨s,ns,by omega,ms⟩

def Inj {α β : Type} (f : α → β) : Prop := ∀ ⦃x y⦄, f x = f y → x = y

def Gone (f : V → α) (x : α) : Prop := ¬ ∃ v, f v = x

theorem Size.range {f : V → α} (s : Size (fun _ : V => True) n)
    (i : Inj f) : Size (fun x => ∃ v, f v = x) n := by
  simpa using s.image f (fun _ _ _ _ e => i e)

theorem Size.rest {f : V → α} {m : Nat} (s : Size (fun _ : V => True) m)
    (i : Inj f) (tot : Size (fun _ : α => True) (m+n)) : Size (Gone f) n :=
  tot.outside (s.range i)

theorem Size.cover {f : α → β} (a : Size A n) (b : Size B n)
    (fi : ∀ x, A x → ∀ y, A y → f x = f y → x = y)
    (im : ∀ x, A x → B (f x)) : ∀ y, B y → ∃ x, A x ∧ f x = y :=
  (a.image f fi).full b (by
    rintro y ⟨x,h,rfl⟩
    exact im x h)

theorem Size.chooseOnto {T : α → β → Prop} (a : Size A n) (b : Size B n)
    (existsHit : ∀ x, A x → ∃ y, B y ∧ T x y)
    (disjoint : ∀ x, A x → ∀ z, A z → ∀ y, B y → T x y → T z y → x = z) :
    ∀ y, B y → ∃ x, A x ∧ T x y := by
  intro y hy
  have ex : ∀ x, ∃ w, A x → B w ∧ T x w := by
    intro x
    by_cases h : A x
    · obtain ⟨z,hz⟩ := existsHit x h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨y,fun e => False.elim (h e)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
  have inj : ∀ x, A x → ∀ z, A z → f x = f z → x = z := by
    intro x hx z hz e
    exact disjoint x hx z hz (f z) (hf z hz).1 (e ▸ (hf x hx).2) (hf z hz).2
  obtain ⟨x,hx,rfl⟩ := a.cover b inj (fun x hx => (hf x hx).1) y hy
  exact ⟨x,hx,(hf x hx).2⟩

theorem Size.reindex {f : α → β} (s : Size B n) (i : Inj f) (onto : ∀ y, ∃ x, f x = y) :
    Size (fun x => B (f x)) n := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice onto
  have gi : ∀ x, B x → ∀ y, B y → g x = g y → x = y := by
    intro x _ y _ eq
    exact (hg _).symm.trans ((congrArg f eq).trans (hg _))
  obtain ⟨l,nd,le,me⟩ := s.image g gi
  refine ⟨l,nd,le,?_⟩
  intro x
  rw [me]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [hg]
  · exact fun h => ⟨f x,h,i (hg _)⟩

end Square

