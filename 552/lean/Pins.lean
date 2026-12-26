import PresSplit

namespace E552.Pres
open E552.Defect E552.Reg E552.Unrestricted

variable {n k C : Nat} {G H J : Rows} {f : Nat → Nat}

def Pins (n : Nat) (G H J : Rows) : Prop :=
  Simple n H ∧ Simple n J ∧ (∀ x, x<n → H x ⊆ G x) ∧ (∀ x, x<n → J x ⊆ G x) ∧
  ∀ x, x<n → ∀ y ∈ J x, y ∉ H x

def Realizes (n : Nat) (G H J : Rows) (f : Nat → Nat) :=
  ∃ R : Rows, Simple n R ∧ (∀ x, x<n → R x ⊆ G x) ∧ (∀ x, x<n → (R x).length=f x) ∧
    (∀ x, x<n → H x ⊆ R x) ∧ ∀ x, x<n → ∀ y ∈ J x, y ∉ R x

/-- Simultaneously require H, forbid J, and prescribe every degree. -/
theorem extend (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (pins : Pins (k^2) G H J)
    (req : ∀ x, x < k^2 → (H x).length ≤ f x)
    (mn : ∀ x, x < k^2 → k+(H x).length ≤ f x + C)
    (lo : ∀ x, x < k^2 → f x+1+(J x).length ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ f x+C+(J x).length)
    (par : S (V (k^2)) f % 2 = 0) (hc : 0<C) (large : strong_threshold C < k) :
    Realizes (k^2) G H J f := by
  obtain ⟨h,j,sh,sj,dis⟩ := pins
  obtain ⟨s',e⟩ := minus s h sh
  have jj : ∀ x, x<k^2 → J x ⊆ Minus G H x := by
    intro x hx y hy
    exact List.mem_filter.mpr ⟨sj x hx hy,decide_eq_true (dis _ hx _ hy)⟩
  let M := Minus (Minus G H) J
  obtain ⟨sm,el⟩ := minus s' j jj
  have spec (x y) : y ∈ M x ↔ (y ∈ G x ∧ y ∉ H x) ∧ y ∉ J x := by simp only [M,minus_mem]
  have um : UniqueCommon (k^2) M := fun x hx z hz ne a ax az b bx bz =>
    u x hx z hz ne a ((spec _ _).mp ax).1.1 ((spec _ _).mp az).1.1
      b ((spec _ _).mp bx).1.1 ((spec _ _).mp bz).1.1
  let g := fun x => f x-(H x).length
  have par' : S (V (k^2)) g % 2 = 0 := by
    have w : S (V (k^2)) (fun x => g x+(H x).length) = S (V (k^2)) f :=
      S_eq fun x hx => Nat.sub_add_cancel (req x (List.mem_range.mp hx))
    rw [S_add] at w
    have ev := evenVol h
    unfold Vol at ev
    omega
  have w (x) (hx : x<k^2) : (M x).length+(J x).length+(H x).length = (G x).length := by
    unfold M
    rw [el _ hx,e _ hx]
  have mn' : ∀ x, x < k^2 → k ≤ g x+C := by
    intro x hx
    have := mn _ hx
    unfold g
    omega
  have lo' : ∀ x, x < k^2 → g x+1 ≤ (M x).length := by
    intro x hx
    have := lo _ hx
    have := w _ hx
    have := req _ hx
    unfold g
    omega
  have hi' : ∀ x, x < k^2 → (M x).length ≤ g x+C := by
    intro x hx
    have := hi _ hx
    have := w _ hx
    unfold g
    omega
  obtain ⟨R,r,eq⟩ := prescribe sm um mn' lo' hi' par' hc large
  have ok (x) (hx : x < k^2) (y) (hy : y ∈ R x) := (spec x y).mp (r.2.1 _ hx hy)
  refine ⟨fun x => R x ++ H x,plus r.1 h (fun x hx y hy => (ok x hx y hy).1.2),?_,?_,?_,?_⟩
  · intro x hx y hy
    exact (List.mem_append.mp hy).elim (fun hy => (ok _ hx _ hy).1.1) (fun hy => sh _ hx hy)
  · intro x hx
    rw [List.length_append,eq _ hx]
    exact Nat.sub_add_cancel (req _ hx)
  · exact fun _ _ _ hy => List.mem_append.mpr (.inr hy)
  · intro x hx y jy e'
    exact (List.mem_append.mp e').elim (fun ry => (ok _ hx _ ry).2 jy) (dis _ hx _ jy)

/-- One regular graph supports all compatible edge and degree constraints. -/
def Flexible (k a : Nat) : Prop :=
  ∃ G : Rows, Simple (k^2) G ∧ UniqueCommon (k^2) G ∧
    (∀ x, x<k^2 → (G x).length=k-a) ∧
    ∀ C, 0<C → strong_threshold C < k → ∀ H J, Pins (k^2) G H J →
    ∀ f : Nat → Nat, S (V (k^2)) f % 2 = 0 →
      (∀ x, x<k^2 → k+(H x).length ≤ f x+C) →
      (∀ x, x<k^2 → f x+1+(J x).length ≤ k-a) →
      Realizes (k^2) G H J f

theorem flexible_iff {a : Nat} : Flexible k a ↔ RegularHost (k^2) (k-a) := by
  constructor
  · rintro ⟨G,s,u,e,_⟩
    exact ⟨G,s,u,e⟩
  rintro ⟨G,s,u,e⟩
  refine ⟨G,s,u,e,?_⟩
  intro C hc large H J pins f par mn lo
  have ck : C < k := by
    unfold strong_threshold at large
    have := Nat.le_max_left (101*C) ((8*C+1)*(10*C+1))
    omega
  refine extend s u pins ?_ mn ?_ ?_ par hc large
  · intro x hx
    have := mn _ hx
    omega
  · intro x hx
    rw [e _ hx]; exact lo _ hx
  · intro x hx
    rw [e _ hx]; have := mn _ hx; omega

theorem bounded_iff_flexible : ¬ UnboundedSaving ↔
    ∃ a L : Nat, ∀ k : Nat, L ≤ k → Flexible k (2*a+1) := by
  constructor
  · intro h
    obtain ⟨a,all⟩ := all_admissible.mp h
    obtain ⟨L,reg⟩ := all (2*a+1) (by omega)
    exact ⟨a,L,fun k hk => flexible_iff.mpr (reg k hk (odd_loss_parity k a))⟩
  rintro ⟨a,L,w⟩ h
  obtain ⟨k,kl,_,bad⟩ := odd_equivalence.mp h a L
  exact bad (flexible_iff.mp (w k kl))

#print axioms extend
#print axioms flexible_iff
#print axioms bounded_iff_flexible
end E552.Pres
