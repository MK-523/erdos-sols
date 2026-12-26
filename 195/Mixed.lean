import FarPairs

/-! A first finite block may include either sign and have arbitrary holes.
Only the two continuation orders use binary comparisons. -/
namespace Erdos195.Mixed
open Erdos195.FarPairs
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def flip {α : Type} (f : Int → α) : Int → α := fun x => f (-x)

@[simp] theorem flip_twice {α : Type} (f : Int → α) : flip (flip f) = f := by
  funext z
  simp [flip]

def Look (P : Int → Prop) (t : Int → Nat) (n : Nat) (f : Int → Int) (i : Int) : Prop :=
  0 ≤ i ∧ i ≤ 1 ∧
  ∀ x y, x%2 ≠ y%2 → ¬P (f x) → ¬P (f y) →
    ((x%2=i → 0 < f x → f x < f y → f y ≤ 5*(n:Int) → t (f x) < t (f y)) ∧
     (y%2=i → f x < 0 → f y < f x → -5*(n:Int) ≤ f y → t (f x) < t (f y)))

def Columns (P : Int → Prop) (t : Int → Nat) (n : Nat) : Prop :=
  ∀ (C : Int) f, Cell f → ∃ i, Look P t n (fun z => 2*f z-C) i

structure Setup (P : Int → Prop) (t : Int → Nat) (n : Nat) : Prop where
  inj : Function.Injective t
  bound : ∀ z, P z → -(n:Int) ≤ z ∧ z ≤ (n:Int)
  first : ∀ a b, P a → ¬P b → t a < t b
  core : Interval P (-512) 512
  forward : Columns P t n
  backward : Columns (flip P) (flip t) n
  avoid : ¬Four t

theorem Setup.turn {P t n} (g : Setup P t n) : Setup (flip P) (flip t) n := by
  refine ⟨?_,?_,fun a b => g.first (-a) (-b),?_,g.backward,?_,?_⟩
  · intro a b e
    have h : -a = -b := g.inj e
    omega
  · intro z hz
    have := g.bound (-z) hz
    omega
  · intro z l h
    exact g.core (-z) (by omega) (by omega)
  · simpa only [flip_twice] using g.forward
  · rintro ⟨a,b,h,k,l⟩
    apply g.avoid
    refine ⟨-a,-b,h,?_,?_⟩
    · rw [show 2*(-b)- -a = -(2*b-a) by omega]
      exact k
    · rw [show 2*(-b)- -a = -(2*b-a) by omega,show 3*(-b)-2*(-a) = -(3*b-2*a) by omega]
      exact l

def Ray (P : Int → Prop) (C z : Int) := 0 < 2*z-C ∧ P (2*z-C)
def Extreme (P : Int → Prop) (C : Int) :=
  0 ≤ C ∧ P (-C) ∧ ∀ z, P z → z%2=C%2 → -C ≤ z

theorem rayValid {P t n C} (g : Setup P t n) (e : Extreme P C) : Valid (Ray P C) := by
  intro f hf
  obtain ⟨r,hr,kr,h⟩ := g.forward C f hf
  dsimp only at h
  refine ⟨r,hr,kr,?_⟩
  intro a b ha hb ea eb pa pb
  obtain ⟨u,v,c,d,l,m⟩ := hf.far a b ha hb
  obtain ⟨ua,pa⟩ := pa
  obtain ⟨ub,pb⟩ := pb
  have an := g.bound _ pa
  have bn := g.bound _ pb
  have cn := e.1
  by_cases order : t (2*f a-C) < t (2*f b-C)
  · apply Classical.byContradiction
    intro miss
    have mc : ¬P (2*f (2*b-a)-C) := fun pc => miss (.inl ⟨by omega,pc⟩)
    have md : ¬P (2*f (3*b-2*a)-C) := fun pd => miss (.inr ⟨by omega,pd⟩)
    have cd := (h (2*b-a) (3*b-2*a) (by omega) mc md).1 (by omega)
      (by omega) (by omega) (by omega)
    have bc := g.first _ _ pb mc
    apply g.avoid
    refine ⟨_,_,order,?_,?_⟩
    · rwa [show 2*(2*f b-C)-(2*f a-C) = 2*f (2*b-a)-C by omega]
    · rwa [show 2*(2*f b-C)-(2*f a-C) = 2*f (2*b-a)-C by omega,
           show 3*(2*f b-C)-2*(2*f a-C) = 2*f (3*b-2*a)-C by omega]
  have ne : t (2*f a-C) ≠ t (2*f b-C) := fun z => by have := g.inj z; omega
  have mc : ¬P (2*f (2*a-b)-C) := fun pc => by have := e.2.2 _ pc (by omega); omega
  have md : ¬P (2*f (3*a-2*b)-C) := fun pd => by have := e.2.2 _ pd (by omega); omega
  have cd := (h (2*a-b) (3*a-2*b) (by omega) mc md).2 (by omega)
    (by omega) (by omega) (by omega)
  have ac := g.first _ _ pa mc
  exfalso
  apply g.avoid
  refine ⟨2*f b-C,2*f a-C,by omega,?_,?_⟩
  · rwa [show 2*(2*f a-C)-(2*f b-C) = 2*f (2*a-b)-C by omega]
  · rwa [show 2*(2*f a-C)-(2*f b-C) = 2*f (2*a-b)-C by omega,
         show 3*(2*f a-C)-2*(2*f b-C) = 2*f (3*a-2*b)-C by omega]

/-- An entire residue modulo four must be missing high up. -/
theorem missing {P : Int → Prop} {l : Int} (n : Nat) (v : Valid P)
    (bound : ∀ z, P z → z ≤ (n:Int)) (hl : 0 ≤ l) (lo : Interval P l (l+31)) :
    ∃ d : Int, 0 ≤ d ∧ d < 4 ∧ ∀ z, 2*l+41 ≤ z → z%4=d → ¬P z := by
  apply Classical.byContradiction
  intro h
  have big : ∀ d, 0 ≤ d → d < 4 → Split P 2 d →
      ∃ B, 2*l+41 ≤ B ∧ Peak P 2 d B := by
    intro d hd kd s
    have ex : ∃ b : Int, 2*l+41 ≤ b ∧ b%4=d ∧ P b := by
      apply Classical.byContradiction
      exact fun no => h ⟨d,hd,kd,fun b a e p => no ⟨b,a,e,p⟩⟩
    obtain ⟨b,bh,be,bp⟩ := ex
    obtain ⟨B,hB,pB⟩ := s.peak n bound b (by omega) bp be
    exact ⟨B,by omega,pB⟩
  obtain ⟨r,u,w,hr,hu,hw,a,b⟩ := descend v hl lo big
  exact no_two_intervals n _ (v.sub r hr) (fun z pz => by have := bound _ pz; omega)
    u w hu hw a b

theorem noEight {P t n C} (g : Setup P t n) (e : Extreme P C)
    (x : Int) (hx : C+360 ≤ x) (all : ∀ j : Int, 0 ≤ j → j < 4 → Ray P C (x+8*j)) :
    False := by
  let r := x%8
  let l := (C-2*r)/16+1
  let Q := fun z => Ray P C (8*z+r)
  have hr : 0 ≤ r ∧ r < 8 := by unfold r; omega
  have hc := e.1
  have hE := g.bound _ e.2.1
  have v : Valid Q := by
    intro f hf
    have cf := Cell.child (Cell.child (Cell.child hf ((r/4)%2) (by omega))
      ((r/2)%2) (by omega)) (r%2) (by omega)
    have eq : (fun z => 2*(2*(2*f z+r/4%2)+r/2%2)+r%2) = fun z => 8*f z+r := by
      funext z
      omega
    rw [eq] at cf
    exact rayValid g e _ cf
  have lo : Interval Q l (l+31) := by
    intro z a b
    unfold l at a b
    exact ⟨by omega,g.core _ (by omega) (by omega)⟩
  have bd : ∀ z, Q z → z ≤ (n:Int) := by
    intro z p
    have := g.bound _ p.2
    omega
  obtain ⟨d,u,w,miss⟩ := missing n v bd (by unfold l; omega) lo
  let j := (d-x/8)%4
  have p : Q (x/8+j) := by
    unfold Q r
    rw [show 8*(x/8+j)+x%8=x+8*j by omega]
    exact all j (by unfold j; omega) (by unfold j; omega)
  exact miss _ (by unfold l r; omega) (by unfold j; omega) p

theorem peak {P t n} (g : Setup P t n) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    ∃ C, Extreme P C ∧ C%2=i := by
  let Q := fun z : Int => P (-z) ∧ z%2=i
  have q : Q i := ⟨g.core _ (by omega) (by omega),by omega⟩
  obtain ⟨C,⟨c,k⟩,mx⟩ := largest Q n ⟨i,hi.1,q⟩
    (fun z h => by have := g.bound _ h.1; omega)
  have := mx i q
  refine ⟨C,⟨by omega,c,?_⟩,k⟩
  intro z p e
  have := mx (-z) ⟨by simpa using p,by omega⟩
  omega

theorem rightShift {P t n C B i} (g : Setup P t n)
    (h : Look P t n (fun z => z) i)
    (a : Extreme P C) (b : Extreme (flip P) B)
    (ci : C%2=i) (bi : B%2=1-i) (le : B ≤ C)
    (y : Int) (yl : 360 ≤ y) (yh : y ≤ 512) (yb : y%2=B%2) :
    P (C+2*y) ∨ P (-(2*C+y)) := by
  unfold Look at h
  dsimp only at h
  have pp := a.2.1
  have py := g.core y (by omega) yh
  have cn := g.bound _ pp
  have cc := a.1
  have yn := g.bound _ py
  have dn : ¬P (3*y-2*(-C)) := by
    intro e
    have := b.2.2 (-(3*y-2*(-C))) (by simpa [flip] using e) (by omega)
    omega
  have dm : ¬P (3*(-C)-2*y) := by
    intro e
    have := a.2.2 _ e (by omega)
    omega
  have ne : t (-C) ≠ t y := fun e => by have := g.inj e; omega
  by_cases ord : t (-C) < t y
  · left
    rw [show C+2*y=2*y-(-C) by omega]
    apply Classical.byContradiction
    intro m
    have r := (h.2.2 (2*y-(-C)) (3*y-2*(-C)) (by omega) m dn).1
      (by omega) (by omega) (by omega) (by omega)
    exact g.avoid ⟨_,_,ord,g.first _ _ py m,r⟩
  · right
    rw [show -(2*C+y)=2*(-C)-y by omega]
    apply Classical.byContradiction
    intro m
    have r := (h.2.2 (2*(-C)-y) (3*(-C)-2*y) (by omega) m dm).2
      (by omega) (by omega) (by omega) (by omega)
    exact g.avoid ⟨y,-C,by omega,g.first _ _ pp m,r⟩

theorem directed {P t n C B i} (g : Setup P t n)
    (h : Look P t n (fun z => z) i)
    (a : Extreme P C) (b : Extreme (flip P) B)
    (ci : C%2=i) (bi : B%2=1-i) (le : B ≤ C) : False := by
  let L := B/2+1
  let Q := Ray (flip P) B
  have cb := b.1
  have cc := a.1
  have hb := g.turn.bound _ b.2.1
  have bd : ∀ z, Q z → z ≤ (n:Int) := by
    intro z p
    have := g.turn.bound _ p.2
    omega
  have lo : Interval Q L (L+31) := by
    intro z l u
    unfold L at l u
    exact ⟨by omega,g.turn.core _ (by omega) (by omega)⟩
  obtain ⟨d,hd,kd,miss⟩ := missing n (rayValid g.turn b) bd (by unfold L; omega) lo
  let y := 360+(2*d-2*C-B-360)%8
  have e : 360 ≤ y ∧ y ≤ 367 ∧ y%2=B%2 ∧ (2*C+y+B)%8=2*d := by
    unfold y
    omega
  apply noEight g a (C+y) (by omega)
  intro j jl jh
  rcases rightShift g h a b ci bi le (y+8*j) (by omega) (by omega) (by omega) with p|p
  · refine ⟨by omega,?_⟩
    rwa [show 2*(C+y+8*j)-C=C+2*(y+8*j) by omega]
  · let z := (2*C+y+8*j+B)/2
    have eq : 2*z-B = 2*C+(y+8*j) := by unfold z; omega
    exfalso
    apply miss z (by unfold L z; omega) (by unfold z; omega)
    refine ⟨by omega,?_⟩
    rw [eq]
    exact p

theorem flipLook {P t n i} (h : Look P t n (fun z => z) i) :
    Look (flip P) (flip t) n (fun z => z) (1-i) := by
  unfold Look at h ⊢
  dsimp only at h ⊢
  obtain ⟨a,b,h⟩ := h
  refine ⟨by omega,by omega,?_⟩
  intro x y ne px py
  obtain ⟨r,l⟩ := h (-x) (-y) (by omega) px py
  constructor
  · intro c u v w
    exact l (by omega) (by omega) (by omega) (by omega)
  · intro c u v w
    exact r (by omega) (by omega) (by omega) (by omega)

theorem mixed_seed {P : Int → Prop} {t : Int → Nat} {n : Nat}
    (inj : Function.Injective t)
    (bound : ∀ z, P z → -(n:Int) ≤ z ∧ z ≤ (n:Int))
    (first : ∀ a b, P a → ¬P b → t a < t b)
    (core : Interval P (-512) 512)
    (root : ∃ i, Look P t n (fun z => z) i)
    (pos : Columns P t n) (neg : Columns (flip P) (flip t) n) : Four t := by
  apply Classical.byContradiction
  intro avoid
  have g : Setup P t n := ⟨inj,bound,first,core,pos,neg,avoid⟩
  obtain ⟨i,h⟩ := root
  have u := h.1
  have v := h.2.1
  obtain ⟨C,a,ci⟩ := peak g i ⟨u,v⟩
  obtain ⟨B,b,bi⟩ := peak g.turn (1-i) (by omega)
  by_cases e : B ≤ C
  · exact directed g h a b ci bi e
  · have a' : Extreme (flip (flip P)) C := by simpa only [flip_twice] using a
    exact directed g.turn (flipLook h) b a' bi (by omega) (by omega)

#print axioms mixed_seed
end Erdos195.Mixed
