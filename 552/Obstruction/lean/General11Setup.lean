import Critical11Rows
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

private theorem pairs {α : Type} {p : α → Prop} {m n : Nat}
    (full : Size p n) (f : α → α) (stay : ∀ x, p x → p (f x))
    (inv : ∀ x, p x → f (f x) = x) (irr : ∀ x, p x → f x ≠ x)
    (le : 2*m≤n) :
    ∃ L : List α, L.Nodup ∧ L.length=2*m ∧ (∀ x ∈ L, p x) ∧ ∀ x ∈ L, f x ∈ L := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨L,nd,len,good,closed⟩ := ih (by omega)
    obtain ⟨A,na,la,ma⟩ := full
    have fresh : ∃ x, p x ∧ x ∉ L := by
      apply Classical.byContradiction
      intro no
      have e := na.length_le_of_subset (show A⊆L from fun {x} hx =>
        Classical.byContradiction fun h => no ⟨x,(ma x).mp hx,h⟩)
      omega
    obtain ⟨x,hx,nx⟩ := fresh
    have fx : f x ∉ L := fun h => nx (inv _ hx ▸ closed _ h)
    refine ⟨f x::x::L,by simp [nd,nx,fx,irr x hx],by simp [len,Nat.mul_succ],?_,?_⟩
    · simp [stay x hx,hx]; exact good
    · intro y hy
      rcases List.mem_cons.mp hy with e|e
      · subst y; simp [inv x hx]
      rcases List.mem_cons.mp e with e|e
      · subst y; simp
      · simp [closed _ e]


private theorem inv_moved {x : K} (u : x ≠ 0) (w : x ≠ 1) : x⁻¹ ≠ x := by
  intro he
  have one := mul_inv x u
  rw [he] at one
  have sq : (x+1)*(x+1) = 0 := by
    rw [mul_add, add_mul, one_mul, mul_one, one, add_comm (1:K) x, add_self]
  by_cases nx : x+1 = 0
  · have t := translate x
    rw [nx,add_zero] at t
    exact w t
  · exact nx (cancel nx (sq.trans (mul_zero _).symm))

private theorem swing (e : Elements K q) {m : Nat} (room : m+1≤q) :
    ∃ U : List K, U.Nodup ∧ U.length=m ∧ 0 ∉ U ∧ ∀ x ∈ U, x⁻¹ ∈ U := by
  by_cases top : m+1=q
  · have sz : Size (fun x : K => x=0) 1 := ⟨[0],by simp⟩
    have ff : Size (fun _ : K => True) (1+m) := by
      rw [Nat.add_comm,top]; exact fieldCount e
    obtain ⟨U,nd,len,mem⟩ := ff.outside sz
    exact ⟨U,nd,len,fun h => (mem _).mp h rfl,fun x h => (mem _).mpr (inv_nz ((mem x).mp h))⟩
  have sz : Size (fun x : K => x ∈ [0,1]) 2 :=
    ⟨[0,1],by simp [zero_ne_one],rfl,fun _ => Iff.rfl⟩
  have ff : Size (fun _ : K => True) (2+(q-2)) := by
    rw [show 2+(q-2)=q by omega]; exact fieldCount e
  let p := fun x : K => x ≠ 0 ∧ x ≠ 1
  have available : Size p (q-2) := by simpa [p] using ff.outside sz
  have stay (x) (hx : p x) : p (x⁻¹) := by
    refine ⟨inv_nz hx.1,fun e => hx.2 ?_⟩
    have := mul_inv _ hx.1
    rw [e,mul_one] at this
    exact this
  obtain ⟨L,nd,len,good,cl⟩ := pairs available (·⁻¹) stay
    (fun _ h => inv_again h.1) (fun _ h => inv_moved h.1 h.2) (m:=m/2) (by omega)
  have nz : 0 ∉ L := fun h => (good _ h).1 rfl
  by_cases eq : m=2*(m/2)
  · exact ⟨L,nd,len.trans eq.symm,nz,cl⟩
  have no : 1 ∉ L := fun h => (good _ h).2 rfl
  have inv_one : (1:K)⁻¹=1 := by
    have z := mul_inv (1:K) (Ne.symm zero_ne_one)
    rwa [one_mul] at z
  refine ⟨1::L,List.nodup_cons.mpr ⟨no,nd⟩,by rw [List.length_cons]; omega,
    by simp [nz,zero_ne_one],?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with a|a
  · subst x; simp [inv_one]
  · simp [cl _ a]


structure Plan (K : Type) [CharTwoField K] (q c m : Nat) where
  A : List K
  U : List K
  nA : A.Nodup
  nU : U.Nodup
  la : A.length=q-2*c
  lu : U.length=m
  a0 : 0 ∉ A
  u0 : 0 ∉ U
  shift : ∀ x ∈ A, x+1 ∈ A
  invert : ∀ x ∈ U, x⁻¹ ∈ U

theorem plan (e : Elements K q) (cp : 0<c) (room : 2*c≤q) (bound : m+1≤q) :
    Nonempty (Plan K q c m) := by
  have sz : Size (fun x : K => x ∈ [0,1]) 2 :=
    ⟨[0,1],by simp [zero_ne_one],rfl,fun _ => Iff.rfl⟩
  have ff : Size (fun _ : K => True) (2+(q-2)) := by
    rw [show 2+(q-2)=q by omega]; exact fieldCount e
  let p := fun x : K => x ≠ 0 ∧ x ≠ 1
  have available : Size p (q-2) := by simpa [p] using ff.outside sz
  have stay (x) (hx : p x) : p (x+1) := by
    have e := plusOne x
    constructor
    · intro h; rw [h,zero_add] at e; exact hx.2 e.symm
    · intro h; rw [h,add_self] at e; exact hx.1 e.symm
  have irr (x : K) (_ : p x) : x+1 ≠ x := by
    intro h
    have e := translate x
    rw [h,add_self] at e
    exact zero_ne_one e
  obtain ⟨L,nd,len,good,cl⟩ := pairs available (fun x => x+1)
    stay (fun x _ => plusOne x) irr (m:=c-1) (by omega)
  have no : 0 ∉ L := fun h => (good _ h).1 rfl
  have no1 : 1 ∉ L := fun h => (good _ h).2 rfl
  have s : Size (fun x => x ∈ 0::1::L) (2*c) :=
    ⟨_,by simp [no,no1,nd,zero_ne_one],by simp only [List.length_cons]; omega,fun _ => Iff.rfl⟩
  have full : Size (fun _ : K => True) (2*c+(q-2*c)) :=
    (Nat.add_sub_cancel' room).symm ▸ fieldCount e
  obtain ⟨A,na,la,ma⟩ := full.outside s
  obtain ⟨U,nu,lu,u0,inv⟩ := swing e bound
  refine ⟨⟨A,U,na,nu,la,lu,fun h => (ma _).mp h (by simp),u0,?_,inv⟩⟩
  intro x hx
  apply (ma _).mpr
  intro eq
  apply (ma _).mp hx
  simp only [List.mem_cons] at eq ⊢
  have back := plusOne x
  rcases eq with e|e|e
  · rw [e,zero_add] at back; exact .inr (.inl back.symm)
  · rw [e,add_self] at back; exact .inl back.symm
  · exact .inr (.inr (back ▸ cl _ e))

abbrev NZ (K : Type) [CharTwoField K] := {x : K // x ≠ 0}
abbrev Axis (M : Plan K q c m) := {x : K // x ∈ M.A}
abbrev Strip (M : Plan K q c m) := {x : K // x ∈ M.U}

theorem axisCount (M : Plan K q c m) : Size (fun _ : Axis M => True) (q-2*c) :=
  sizeSubtype _ M.nA M.la

theorem stripCount (M : Plan K q c m) : Size (fun _ : Strip M => True) m :=
  sizeSubtype _ M.nU M.lu

theorem nzCount (e : Elements K q) : Size (fun _ : NZ K => True) (q-1) := by
  have one : Size (fun x : K => x=0) 1 := ⟨[0],by simp⟩
  have ge : 1 ≤ q := by rw [←e.count]; exact List.length_pos_of_mem (e.all 0)
  have full : Size (fun _ : K => True) (1+(q-1)) :=
    (Nat.add_sub_cancel' ge).symm ▸ fieldCount e
  obtain ⟨L,nd,len,mem⟩ := full.outside one
  apply parametrized (sizeSubtype L nd len)
    (fun x => (⟨x.val,(mem _).mp x.property⟩ : NZ K))
  · exact fun _ _ h => Subtype.ext (congrArg (fun x : NZ K => x.val) h)
  · intro y; exact iff_true_intro ⟨⟨y.val,(mem _).mpr y.property⟩,rfl⟩ |>.symm

variable {M : Plan K q c m}

theorem an (a : Axis M) : a.val ≠ 0 := fun h => M.a0 (h ▸ a.property)
theorem un (s : Strip M) : s.val ≠ 0 := fun h => M.u0 (h ▸ s.property)
theorem nzMul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 :=
  fun h => hy (cancel hx (h.trans (mul_zero _).symm))

end Square.General
