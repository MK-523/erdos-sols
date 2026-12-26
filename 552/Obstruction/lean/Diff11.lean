import Joint11
namespace E552.Robust
open E552.Defect E552.Network E552.Pres
variable {N x y u v d p t : Nat} {G H : Rows} {A : List Nat}

def both (G H : Rows) := Minus G (Minus G H)

theorem both_mem : y ∈ both G H x ↔ y ∈ G x ∧ y ∈ H x := by
  simp [both,Minus]
  grind

theorem diff (s : Simple N G) (h : Simple N H) : Simple N (Minus G H) := by
    constructor
    · exact fun x hx => List.filter_sublist.nodup (s.nodup x hx)
    · exact fun x hx y hy => s.bound x hx y (minus_mem.mp hy).1
    · exact fun x hx e => s.loopless x hx (minus_mem.mp e).1
    · intro x hx y hy
      obtain ⟨edge,out⟩ := minus_mem.mp hy
      exact minus_mem.mpr ⟨s.symm x hx y edge,
        fun e => out (h.symm y (s.bound x hx y edge) x e)⟩

theorem shared (s : Simple N G) (h : Simple N H) :
    Simple N (both G H) ∧ ∀ x, x<N → (both G H x).length + (Minus G H x).length = (G x).length :=
  minus s (diff s h) (fun _ _ _ hy => (minus_mem.mp hy).1)

def loss (G H : Rows) (x : Nat) := (Minus G H x).length
def edits (N : Nat) (G H : Rows) := S (V N) (loss G H)

theorem changes (s : Simple N G) (h : Simple N H) (xb : x<N) :
    loss H G x + (G x).length = loss G H x + (H x).length := by
  have e : (both G H x).Perm (both H G x) := by
    apply (List.perm_ext_iff_of_nodup ((shared s h).1.nodup x xb) ((shared h s).1.nodup x xb)).mpr
    intro i
    rw [both_mem,both_mem,and_comm]
  have same := e.length_eq
  have := (shared s h).2 x xb
  have := (shared h s).2 x xb
  unfold loss
  omega

theorem decompose (s : Simple N G) (h : Simple N H) (xb : x<N) (f : Nat → Nat) :
    S (G x) f = S (both G H x) f + S (Minus G H x) f := by
  rw [S_sub ((shared s h).1.nodup x xb) (s.nodup x xb)
    (show both G H x ⊆ G x from fun _ e => (both_mem.mp e).1),
    S_sub ((diff s h).nodup x xb) (s.nodup x xb)
    (show Minus G H x ⊆ G x from fun _ e => (minus_mem.mp e).1),← S_add]
  refine S_eq fun i hi => ?_
  by_cases e : i ∈ H x <;> simp [both_mem,minus_mem,e,hi]

def middle (G H : Rows) (x y : Nat) := S (both G H x) (hits G (both G H y))

theorem endpoints (s : Simple N G) (h : Simple N H) (un : UniqueCommon N G)
    (xb : x<N) (yb : y<N) (new : y ∈ Minus H G x) :
    walks3 G x y ≤ middle G H x y + loss G H x + loss G H y := by
  have sh := (shared s h).1
  have sd := diff s h
  have ey := (minus_mem.mp new).2
  have st : x ∉ G y := fun e => ey (s.symm y yb x e)
  have cut (a b : Nat) (ab : a<N) (bb : b<N) (miss : b ∉ G a)
      (C : List Nat) (sub : C.Sublist (G b)) :
      S (Minus G H a) (hits G C) ≤ loss G H a := by
    unfold loss
    conv => rhs; rw [← Nat.mul_one (Minus G H a).length,← S_const]
    refine S_le fun v hv => ?_
    have av := (minus_mem.mp hv).1
    have p := common_le_one s un bb (sd.bound a ab v hv) (fun eq => miss (eq.symm ▸ av))
    refine Nat.le_trans ?_ p
    unfold hits
    apply List.Sublist.length_le
    exact List.Sublist.filter _ (by exact sub)
  unfold walks3 middle
  rw [decompose s h yb,hits_swap s (sh.bound y yb) (s.bound x xb),decompose s h xb]
  have first := cut x y xb yb ey (both G H y) List.filter_sublist
  have last := cut y x yb xb st (G x) (List.Sublist.refl _)
  omega

end E552.Robust
#print axioms E552.Robust.endpoints
