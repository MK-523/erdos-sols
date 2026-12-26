import Std

/-!
A finite ray with arbitrarily ordered entries and opposite binary continuation
rules cannot have a long initial interval. Only far pairs are needed.
-/

namespace Erdos195.FarPairs
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- The coordinates in a binary residue, with zero at its first ray point. -/
inductive Cell : (Int → Int) → Prop
  | base : Cell (fun z => z)
  | child {f} (hf : Cell f) (r : Int) (hr : 0 ≤ r ∧ r ≤ 1) :
    Cell (fun z => 2 * f z + r)

/-- A preferred child at every binary residue, recorded only on far pairs. -/
def Valid (P : Int → Prop) : Prop :=
  ∀ f, Cell f → ∃ r : Int, 0 ≤ r ∧ r ≤ 1 ∧
    ∀ a b, 0 ≤ a → 2*a < b → a%2 = r → b%2 ≠ r → P (f a) → P (f b) →
      P (f (2*b-a)) ∨ P (f (3*b-2*a))

def Interval (P : Int → Prop) (l h : Int) : Prop :=
  ∀ z, l ≤ z → z ≤ h → P z

theorem Valid.sub {P : Int → Prop} (v : Valid P) (r : Int) (hr : 0 ≤ r ∧ r ≤ 1) :
    Valid (fun z => P (2*z+r)) := fun _ hf => v _ (Cell.child hf r hr)

theorem largest (P : Int → Prop) (n : Nat) (h : ∃ x, 0 ≤ x ∧ P x)
    (bound : ∀ x, P x → x ≤ (n : Int)) : ∃ m, P m ∧ ∀ x, P x → x ≤ m := by
  induction n with
  | zero =>
    obtain ⟨x,hx,px⟩ := h
    have := bound x px
    exact ⟨x,px,fun y py => by have := bound y py; omega⟩
  | succ n ih =>
    by_cases hn : P (↑(n+1 : Nat))
    · exact ⟨_,hn,bound⟩
    · apply ih
      intro x px
      have := bound x px
      have ne : x ≠ ↑(n+1 : Nat) := by intro e; exact hn (e ▸ px)
      omega

/-- d is the residue of the disfavored child modulo 2q. -/
def Split (P : Int → Prop) (q d : Int) : Prop :=
  ∀ a b : Int, 0 ≤ a → 2*a < b → a%q = d%q → a%(2*q) ≠ d → b%(2*q) = d →
    P a → P b → P (2*b-a) ∨ P (3*b-2*a)

theorem Valid.split1 {P : Int → Prop} (v : Valid P) :
    ∃ d, 0 ≤ d ∧ d < 2 ∧ Split P 1 d := by
  obtain ⟨r,hr,kr,h⟩ := v _ .base
  exact ⟨1-r, by omega, by omega, fun a b ha hb _ ea eb =>
    h a b ha hb (by omega) (by omega)⟩

theorem Valid.split2 {P : Int → Prop} (v : Valid P) (r : Int) (hr : 0 ≤ r) (kr : r < 2) :
    ∃ d, 0 ≤ d ∧ d < 4 ∧ d%2 = r ∧ Split P 2 d := by
  have s := v.sub (r%2) (by omega)
  obtain ⟨d,hd,kd,h⟩ := s.split1
  refine ⟨2*d+r%2,by omega,by omega,by omega,?_⟩
  intro a b ha hb e ea eb pa pb
  have H := h (a/2) (b/2) (by omega) (by omega) (by omega) (by omega) (by omega)
  change P (2*(a/2)+r%2) → P (2*(b/2)+r%2) →
    P (2*(2*(b/2)-a/2)+r%2) ∨ P (2*(3*(b/2)-2*(a/2))+r%2) at H
  rw [show 2*(a/2)+r%2=a by omega, show 2*(b/2)+r%2=b by omega,
      show 2*(2*(b/2)-a/2)+r%2=2*b-a by omega,
      show 2*(3*(b/2)-2*(a/2))+r%2=3*b-2*a by omega] at H
  exact H pa pb

theorem Valid.split4 {P : Int → Prop} (v : Valid P) (r : Int) (hr : 0 ≤ r) (kr : r < 4) :
    ∃ d, 0 ≤ d ∧ d < 8 ∧ d%4 = r ∧ Split P 4 d := by
  have s := v.sub (r%2) (by omega)
  obtain ⟨d,hd,kd,ed,h⟩ := s.split2 (r/2) (by omega) (by omega)
  refine ⟨2*d+r%2,by omega,by omega,by omega,?_⟩
  intro a b ha hb e ea eb pa pb
  have H := h (a/2) (b/2) (by omega) (by omega) (by omega) (by omega) (by omega)
  change P (2*(a/2)+r%2) → P (2*(b/2)+r%2) →
    P (2*(2*(b/2)-a/2)+r%2) ∨ P (2*(3*(b/2)-2*(a/2))+r%2) at H
  rw [show 2*(a/2)+r%2=a by omega, show 2*(b/2)+r%2=b by omega,
      show 2*(2*(b/2)-a/2)+r%2=2*b-a by omega,
      show 2*(3*(b/2)-2*(a/2))+r%2=3*b-2*a by omega] at H
  exact H pa pb

theorem Valid.split8 {P : Int → Prop} (v : Valid P) (r : Int) (hr : 0 ≤ r) (kr : r < 8) :
    ∃ d, 0 ≤ d ∧ d < 16 ∧ d%8 = r ∧ Split P 8 d := by
  have s := v.sub (r%2) (by omega)
  obtain ⟨d,hd,kd,ed,h⟩ := s.split4 (r/2) (by omega) (by omega)
  refine ⟨2*d+r%2,by omega,by omega,by omega,?_⟩
  intro a b ha hb e ea eb pa pb
  have H := h (a/2) (b/2) (by omega) (by omega) (by omega) (by omega) (by omega)
  change P (2*(a/2)+r%2) → P (2*(b/2)+r%2) →
    P (2*(2*(b/2)-a/2)+r%2) ∨ P (2*(3*(b/2)-2*(a/2))+r%2) at H
  rw [show 2*(a/2)+r%2=a by omega, show 2*(b/2)+r%2=b by omega,
      show 2*(2*(b/2)-a/2)+r%2=2*b-a by omega,
      show 2*(3*(b/2)-2*(a/2))+r%2=3*b-2*a by omega] at H
  exact H pa pb

/-- The largest point in a disfavored residue reflects distant preferred points. -/
structure Peak (P : Int → Prop) (q d B : Int) : Prop where
  mem : P B
  res : B%(2*q) = d
  bound : ∀ z, P z → z%(2*q) = d → z ≤ B
  mirror : ∀ i, 0 ≤ i → 2*i < B → i%q = d%q → i%(2*q) ≠ d → P i → P (2*B-i)

theorem Split.peak {P : Int → Prop} {q d : Int} (s : Split P q d)
    (n : Nat) (bound : ∀ z, P z → z ≤ (n : Int))
    (b : Int) (hb : 0 ≤ b) (pb : P b) (eb : b%(2*q) = d) :
    ∃ B, b ≤ B ∧ Peak P q d B := by
  let Q := fun z : Int => P z ∧ z%(2*q) = d
  have qb : Q b := ⟨pb,eb⟩
  obtain ⟨B,⟨pB,eB⟩,mx⟩ := largest Q n ⟨b,hb,qb⟩ (fun z pz => bound _ pz.1)
  refine ⟨B,mx _ qb,pB,eB,fun z pz ez => mx z ⟨pz,ez⟩,?_⟩
  intro i hi h e ei pi
  rcases s i B hi h e ei eB pi pB with ok|bad
  · exact ok
  have ed : (3*B-2*i)%(2*q) = d := by
    have ex : 3*B-2*i = B + (B/q - i/q) * (2*q) := by
      have hbq : B%q = d%q := by
        rw [← eB]
        exact (Int.emod_emod_of_dvd B (show q ∣ 2*q from ⟨2,Int.mul_comm _ _⟩)).symm
      rw [Int.mul_comm 2 q, ← Int.mul_assoc, Int.sub_mul, Int.mul_comm (B/q),
          Int.mul_comm (i/q)]
      have := Int.emod_add_mul_ediv B q
      have := Int.emod_add_mul_ediv i q
      omega
    rw [ex,Int.add_mul_emod_self_right,eB]
  have := mx _ ⟨bad,ed⟩
  omega

/-- Two nested reflections place a peak well above the upper interval. -/
theorem highPeak {P : Int → Prop} {l h d : Int} (v : Valid P)
    (n : Nat) (bound : ∀ z, P z → z ≤ (n : Int))
    (hl : 0 ≤ l) (hh : 2*l+15 ≤ h)
    (lo : Interval P l (l+15)) (hi : Interval P h (h+31))
    (hd : 0 ≤ d) (kd : d < 4) (s : Split P 2 d) :
    ∃ B, 4*h-3*l+27 ≤ B ∧ Peak P 2 d B := by
  obtain ⟨e,he,ke,ee,u⟩ := v.split4 d hd kd
  obtain ⟨f,hf,kf,ef,w⟩ := v.split8 e he ke
  let b := h + 16 + (f-h)%16
  have hb : h+16 ≤ b ∧ b ≤ h+31 ∧ b%16=f := by unfold b; omega
  obtain ⟨A,hA,pA⟩ := w.peak n bound b (by omega) (hi b (by omega) (by omega)) (by omega)
  let i := l + (f+8-l)%16
  have qi : l ≤ i ∧ i ≤ l+15 ∧ i%8=e ∧ i%16 ≠ f := by unfold i; omega
  have pi := pA.mirror i (by omega) (by omega) (by omega) (by omega)
    (lo i (by omega) (by omega))
  have := pA.res
  obtain ⟨C,hC,pC⟩ := u.peak n bound (2*A-i) (by omega) pi (by omega)
  let j := l + (e+4-l)%8
  have qj : l ≤ j ∧ j ≤ l+7 ∧ j%4=d ∧ j%8 ≠ e := by unfold j; omega
  have pj := pC.mirror j (by omega) (by omega) (by omega) (by omega)
    (lo j (by omega) (by omega))
  have := pC.res
  obtain ⟨B,hB,pB⟩ := s.peak n bound (2*C-j) (by omega) pj (by omega)
  exact ⟨B,by omega,pB⟩

/-- Given i in the preferred part of the second child, the reflected value
2B - i is so high that pairing it with x forces a point in the first child. -/
theorem force {P : Int → Prop} {r d B h : Int}
    (s : Split P 1 r) (p : Peak P 2 d B) (e : d%2 = r)
    (hh : 0 ≤ h) (hB : 2*h+41 ≤ B)
    (hi : Interval P h (h+31)) (i x : Int)
    (ai : h ≤ i) (bi : i ≤ h+19) (ci : i%2 = r) (di : i%4 ≠ d)
    (ax : h ≤ x) (bx : x ≤ h+31) (cx : x%2 ≠ r) : P (4*B-2*i-x) := by
  have pt := p.mirror i (by omega) (by omega) (by omega) (by omega)
    (hi i ai (by omega))
  rcases s x (2*B-i) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hi x ax bx) pt with ok|bad
  · rwa [show 2*(2*B-i)-x = 4*B-2*i-x by omega] at ok
  · have res := p.res
    have := p.bound _ bad (by
      rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with rfl|rfl|rfl|rfl <;> omega)
    omega

theorem decompose (m : Int) (a : 0 ≤ m) (b : m ≤ 31) :
    ∃ k j : Int, 0 ≤ k ∧ k ≤ 4 ∧ 0 ≤ j ∧ j ≤ 15 ∧ m = 4*k+j := by
  by_cases h : m ≤ 15
  · exact ⟨0,m,by omega⟩
  exact ⟨4,m-16,by omega⟩

/-- Pass to the preferred parity. The upper interval provides the new lower
interval. The reflected points give a new full interval of length 32. -/
theorem descend {P : Int → Prop} {h : Int} (v : Valid P)
    (hh : 0 ≤ h) (hi : Interval P h (h+31))
    (large : ∀ d, 0 ≤ d → d < 4 → Split P 2 d →
      ∃ B, 2*h+41 ≤ B ∧ Peak P 2 d B) :
    ∃ r l' h' : Int, (0 ≤ r ∧ r ≤ 1) ∧ 0 ≤ l' ∧ 2*l'+15 ≤ h' ∧
      Interval (fun z => P (2*z+r)) l' (l'+15) ∧
      Interval (fun z => P (2*z+r)) h' (h'+31) := by
  obtain ⟨r,hr,kr,s⟩ := v.split1
  obtain ⟨d,hd,kd,e,t⟩ := v.split2 r hr kr
  obtain ⟨B,hB,p⟩ := large d hd kd t
  let i := h + (d+2-h)%4
  let x := h + (1-r-h)%2
  have qi : h ≤ i ∧ i ≤ h+3 ∧ i%2 = r ∧ i%4 ≠ d := by unfold i; omega
  have qx : h ≤ x ∧ x ≤ h+1 ∧ x%2 ≠ r := by unfold x; omega
  let l' := x/2
  let h' := (4*B-2*i-x-62)/2
  have ql : 2*l' + (1-r) = x := by unfold l'; omega
  have qh : 2*h' + (1-r) = 4*B-2*i-x-62 := by unfold h'; omega
  refine ⟨1-r,l',h',by omega,by omega,by omega,?_,?_⟩
  · intro z a b
    exact hi _ (by omega) (by omega)
  · intro z a b
    obtain ⟨k,j,ka,kb,ja,jb,eq⟩ := decompose (h'+31-z) (by omega) (by omega)
    have hz := force s p e hh hB hi (i+4*k) (x+2*j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show 4*B-2*(i+4*k)-(x+2*j) = 2*z+(1-r) by omega] at hz

theorem no_two_intervals (n : Nat) (P : Int → Prop) (v : Valid P)
    (bound : ∀ z, P z → z ≤ (n : Int)) (l h : Int)
    (hl : 0 ≤ l) (hh : 2*l+15 ≤ h)
    (lo : Interval P l (l+15)) (hi : Interval P h (h+31)) : False := by
  induction n generalizing P l h with
  | zero =>
    have := bound h (hi h (by omega) (by omega))
    omega
  | succ n ih =>
    have large : ∀ d, 0 ≤ d → d < 4 → Split P 2 d →
        ∃ B, 2*h+41 ≤ B ∧ Peak P 2 d B := by
      intro d hd kd s
      obtain ⟨B,hB,pB⟩ := highPeak v (n+1) bound hl hh lo hi hd kd s
      exact ⟨B,by omega,pB⟩
    obtain ⟨r,u,w,hr,hu,hw,a,b⟩ := descend v (by omega) hi large
    exact ih _ (v.sub r hr) (fun z pz => by have := bound _ pz; omega) u w hu hw a b

theorem no_thirty_two (n : Nat) (P : Int → Prop) (v : Valid P)
    (bound : ∀ z, P z → z ≤ (n : Int)) (p : Interval P 0 31) : False := by
  have large : ∀ d, 0 ≤ d → d < 4 → Split P 2 d →
      ∃ B, 2*0+41 ≤ B ∧ Peak P 2 d B := by
    intro d hd kd s
    obtain ⟨e,he,ke,ee,t⟩ := v.split4 d hd kd
    obtain ⟨C,hC,pC⟩ := t.peak n bound (24+e) (by omega) (p _ (by omega) (by omega)) (by omega)
    let j := (e+4)%8
    have qj : 0 ≤ j ∧ j ≤ 7 ∧ j%4=d ∧ j%8 ≠ e := by unfold j; omega
    have pj := pC.mirror j (by omega) (by omega) (by omega) (by omega)
      (p j (by omega) (by omega))
    have := pC.res
    obtain ⟨B,hB,pB⟩ := s.peak n bound (2*C-j) (by omega) pj (by omega)
    exact ⟨B,by omega,pB⟩
  obtain ⟨r,u,w,hr,hu,hw,a,b⟩ := descend v (by omega) p large
  exact no_two_intervals n _ (v.sub r hr) (fun z pz => by have := bound _ pz; omega)
    u w hu hw a b

#print axioms no_thirty_two

/-- Signed affine maps attached to coordinates in a cell. -/
theorem Cell.far {f : Int → Int} (hf : Cell f) (a b : Int) (ha : 0 ≤ a) (hb : 2*a < b) :
    0 ≤ f a ∧ 2*f a < f b ∧
    f (2*b-a) = 2*f b-f a ∧ f (3*b-2*a) = 3*f b-2*f a ∧
    f (2*a-b) = 2*f a-f b ∧ f (3*a-2*b) = 3*f a-2*f b := by
  induction hf with
  | base => dsimp; omega
  | child hf r hr ih => dsimp; omega

/-- The finite continuation window on each side uses opposite child priorities.
Only pairs outside the seed are compared. -/
def Opposite (rank : Int → Nat) (P : Int → Prop) (n : Nat) : Prop :=
  ∀ f, Cell f → ∃ r : Int, 0 ≤ r ∧ r ≤ 1 ∧
    ∀ x y, x%2 ≠ y%2 → ¬P (f x) → ¬P (f y) →
      ((x%2 = r → 0 < f x → 4*f x < 3*f y → 2*f y ≤ 3*f x →
          f y ≤ 3*n → rank (f x) < rank (f y)) ∧
       (y%2 = r → f x < 0 → f y ≤ 2*f x →
          -2*(n : Int) ≤ f y → rank (f x) < rank (f y)))

def Four (rank : Int → Nat) : Prop :=
  ∃ a b, rank a < rank b ∧ rank b < rank (2*b-a) ∧ rank (2*b-a) < rank (3*b-2*a)

/-- The first finite ray block has arbitrary internal order and arbitrary holes.
The continuation window alone forces a four-term progression. -/
theorem arbitrary_seed (n : Nat) (P : Int → Prop) (rank : Int → Nat)
    (inj : Function.Injective rank)
    (bounds : ∀ z, P z → 0 ≤ z ∧ z ≤ (n : Int))
    (first : ∀ a b, P a → ¬P b → rank a < rank b)
    (next : Opposite rank P n)
    (p : Interval P 0 31) : Four rank := by
  apply Classical.byContradiction
  intro avoid
  apply no_thirty_two n P _ (fun z pz => (bounds z pz).2) p
  intro f hf
  obtain ⟨r,hr,kr,h⟩ := next f hf
  refine ⟨r,hr,kr,?_⟩
  intro a b ha hb ea eb pa pb
  obtain ⟨u,v,c,d,e,g⟩ := hf.far a b ha hb
  have bn := (bounds _ pb).2
  by_cases order : rank (f a) < rank (f b)
  · apply Classical.byContradiction
    intro miss
    have mc : ¬P (f (2*b-a)) := fun q => miss (.inl q)
    have md : ¬P (f (3*b-2*a)) := fun q => miss (.inr q)
    have cd := (h (2*b-a) (3*b-2*a) (by omega) mc md).1 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have bc := first _ _ pb mc
    rw [c,d] at cd
    rw [c] at bc
    exact avoid ⟨f a,f b,order,bc,cd⟩
  have ne : rank (f a) ≠ rank (f b) := fun q => by have := inj q; omega
  have mc : ¬P (f (2*a-b)) := fun q => by have := bounds _ q; omega
  have md : ¬P (f (3*a-2*b)) := fun q => by have := bounds _ q; omega
  have cd := (h (2*a-b) (3*a-2*b) (by omega) mc md).2 (by omega) (by omega)
    (by omega) (by omega)
  have ac := first _ _ pa mc
  rw [e,g] at cd
  rw [e] at ac
  exact (avoid ⟨f b,f a,by omega,ac,cd⟩).elim

#print axioms arbitrary_seed
end Erdos195.FarPairs
