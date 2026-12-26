import AffPlane
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}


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

theorem plusOne (x : K) : x+1+1=x := by
  rw [add_assoc, add_self, add_zero]

theorem translate (x : K) : x+(x+1)=1 := undo x _

private theorem axes (e : Elements K q) (h : 2*c≤q) :
    ∃ A : List K, A.Nodup ∧ A.length=q-2*c ∧ ∀ x ∈ A, x+1 ∈ A := by
  have irr (x : K) (_ : True) : x+1 ≠ x := by
    intro hx
    have eq := translate x
    rw [hx,add_self] at eq
    exact zero_ne_one eq
  obtain ⟨L,nd,len,_,cl⟩ := pairs (fieldCount e) (fun x => x+1)
    (fun _ _ => trivial) (fun x _ => plusOne x) irr h
  have sz : Size (fun x => x ∈ L) (2*c) := ⟨L,nd,len,fun _ => Iff.rfl⟩
  have ff : Size (fun _ : K => True) (2*c+(q-2*c)) :=
    (Nat.add_sub_cancel' h).symm ▸ fieldCount e
  obtain ⟨A,na,la,ma⟩ := ff.outside sz
  refine ⟨A,na,la,fun x hx => (ma _).mpr fun eq => (ma x).mp hx ?_⟩
  exact plusOne x ▸ cl _ eq

theorem inv_nz {x : K} (u : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro he
  have := mul_inv x u
  rw [he,mul_zero] at this
  exact zero_ne_one this

theorem inv_again {x : K} (u : x ≠ 0) : (x⁻¹)⁻¹=x := by
  apply cancel (inv_nz u)
  rw [mul_inv _ (inv_nz u),mul_comm _ x,mul_inv x u]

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

private theorem swing (e : Elements K q) {m : Nat} (room : m+2≤q) :
    ∃ U : List K, U.Nodup ∧ U.length=m ∧ 0 ∉ U ∧ ∀ x ∈ U, x⁻¹ ∈ U := by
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

structure Plan (K : Type) [CharTwoField K] (q c : Nat) where
  A : List K
  F : List K
  U : List K
  nA : A.Nodup
  nZ : (F++U).Nodup
  la : A.length=q-2*c
  lf : F.length=2*c-1
  lz : (F++U).length=c^2
  zero : 0 ∉ F++U
  shift : ∀ x ∈ A, x+1 ∈ A
  invert : ∀ x ∈ U, x⁻¹ ∈ U

theorem plan (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) : Nonempty (Plan K q c) := by
  have eq : 2*c-1+(c-1)^2=c^2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt cp)
    simp only [Nat.succ_sub_one,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
    omega
  obtain ⟨A,na,la,sh⟩ := axes e (c:=c) (by omega)
  obtain ⟨U,nu,lu,nz,inv⟩ := swing e (m:=(c-1)^2) (by omega)
  have sz : Size (fun x => x ∈ (0::U)) (1+(c-1)^2) :=
    ⟨0::U,List.nodup_cons.mpr ⟨nz,nu⟩,by rw [List.length_cons,lu,Nat.add_comm],fun _ => Iff.rfl⟩
  have ff : Size (fun _ : K => True) ((1+(c-1)^2)+(q-(1+(c-1)^2))) := by
    rw [show (1+(c-1)^2)+(q-(1+(c-1)^2))=q by omega]
    exact fieldCount e
  obtain ⟨T,nt,lt,mt⟩ := ff.outside sz
  let F := T.take (2*c-1)
  have sub : F⊆T := List.take_subset _ _
  have nf : F.Nodup := nt.take
  have len : F.length=2*c-1 := by simp [F,lt,Nat.min_eq_left (show 2*c-1≤q-(1+(c-1)^2) by omega)]
  have dis (x) (hx : x ∈ F) : x ≠ 0 ∧ x ∉ U := by simpa using (mt x).mp (sub hx)
  exact ⟨⟨A,F,U,na,List.nodup_append.mpr ⟨nf,nu,fun x hx _ hy e => (dis x hx).2 (e.symm ▸ hy)⟩,
    la,len,by rw [List.length_append,len,lu,eq],
    by simp [nz,show 0 ∉ F from fun h => (dis 0 h).1 rfl],sh,inv⟩⟩

end Square.Critical
