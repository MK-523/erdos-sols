import Std

/-!
Exact test for merging two orders on the two integer rays.
Only ranks on the same side are prescribed. The final conversion
from an injective natural rank to an enumeration allows rank gaps.
-/
namespace Erdos195.Merge

def side (x : Int) : Nat := if x < 0 then 0 else 1

theorem bit (x : Int) : side x ≤ 1 := by unfold side; split <;> omega

def AP (a b c d : Int) : Prop := a ≠ b ∧ a+c = 2*b ∧ b+d = 2*c

def Avoid (r : Int → Nat) : Prop :=
  ∀ a b c d, AP a b c d → r a < r b → r b < r c → r c < r d → False

def Compatible (t : Int → Nat) (x y : Int) : Prop :=
  side x = side y → t x < t y

def Live (t : Int → Nat) (a b c d : Int) : Prop :=
  AP a b c d ∧ Compatible t a b ∧ Compatible t b c ∧ Compatible t c d

def Need (t : Int → Nat) (y x : Int) : Prop :=
  side y ≠ side x ∧ ∃ a b c d, Live t a b c d ∧
    ((x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d))

def Cap (t : Int → Nat) (x : Int) (m : Nat) : Prop :=
  ∀ u y, side u = side x → t u ≤ t x → Need t y u → t y < m

structure Test (t : Int → Nat) : Prop where
  localInj : ∀ x y, side x = side y → t x = t y → x = y
  ray : ∀ a b c d, Live t a b c d → side a = side d → False
  consistent : ∀ x y z w, Need t y x → Need t z w →
    side x = side z → t x ≤ t z → side w = side y → t w ≤ t y → False

structure Extension (t r : Int → Nat) : Prop where
  inj : Function.Injective r
  same : ∀ x y, side x = side y → (r x < r y ↔ t x < t y)
  free : Avoid r

private theorem least (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ k, k < n ∧ p k
    · obtain ⟨k,hk,hp⟩ := e
      exact ih k hk hp
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun h => e ⟨k,h,hk⟩)⟩

private theorem transitions {a b c d : Int} (h : AP a b c d) :
    (side a ≠ side b → side b = side c ∧ side c = side d) ∧
    (side b ≠ side c → side a = side b ∧ side c = side d) ∧
    (side c ≠ side d → side a = side b ∧ side b = side c) ∧
    (side a = side d → side a = side b ∧ side b = side c ∧ side c = side d) := by
  obtain ⟨_,_,_⟩ := h
  unfold side
  split <;> split <;> split <;> split <;> omega

private theorem bound {r : Int → Nat} (inj : Function.Injective r) (t : Int → Nat)
    (n : Nat) : ∃ m, ∀ y, r y < n → t y < m := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    obtain ⟨m,b⟩ := ih
    by_cases e : ∃ x, r x = n
    · obtain ⟨x,hx⟩ := e
      refine ⟨m+t x+1,fun y hy => ?_⟩
      by_cases lt : r y < n
      · have := b y lt
        omega
      have := inj (show r y = r x by omega)
      subst y
      omega
    · exact ⟨m,fun y hy => b y (by have ne : r y ≠ n := fun q => e ⟨y,q⟩; omega)⟩


/-- On its own ray every point begins an ordered triple extending
back to the opposite side. Take the least rank sufficiently far out. -/
theorem outgoing {t : Int → Nat}
    (hinj : ∀ x y, side x = side y → t x = t y → x = y) (y : Int) (k : Nat) :
    ∃ x, Need t y x ∧ k ≤ x.natAbs := by
  let r (x : Int) := 2*t x + side x
  have inj : Function.Injective r := by
    intro a b e
    have := bit a
    have := bit b
    unfold r at e
    exact hinj a b (by omega) (by omega)
  obtain ⟨m,hm⟩ := bound inj Int.natAbs (r y + 1)
  let L := m + 2*y.natAbs + k + 1
  let large (z : Int) := side z = side y ∧ L ≤ z.natAbs
  have e : ∃ n, ∃ z, large z ∧ t z = n := by
    by_cases s : y < 0
    · exact ⟨_, -(L : Int), ⟨by unfold side L; split <;> omega,by omega⟩,rfl⟩
    · exact ⟨_, (L : Int), ⟨by unfold side; split <;> omega,by omega⟩,rfl⟩
  obtain ⟨n,⟨z,⟨s,l⟩,ez⟩,h⟩ := least _ e
  have yz : t y < t z := by
    apply Nat.lt_of_not_ge
    intro p
    have a := hm z (by unfold r; omega)
    unfold L at l
    omega
  have geo : side (2*z-y) = side y ∧ L ≤ (2*z-y).natAbs ∧ z ≠ 2*z-y ∧
      side y ≠ side (2*y-z) ∧ k ≤ (2*y-z).natAbs ∧ 2*y-z ≠ y := by
    have ll : L = m + 2*y.natAbs + k + 1 := rfl
    unfold side at *
    by_cases a : z < 0 <;> by_cases b : y < 0 <;>
      simp only [a,b,if_true,if_false] at s ⊢ <;>
      (try split) <;> (try split) <;> omega
  obtain ⟨sw,lw,ne,opp,ax,xy⟩ := geo
  have le := h _ ⟨2*z-y,⟨sw,lw⟩,rfl⟩
  have diff : t z ≠ t (2*z-y) := fun p => ne (hinj _ _ (s.trans sw.symm) p)
  refine ⟨2*y-z,⟨opp,2*y-z,y,z,2*z-y,?_,.inl ⟨rfl,rfl⟩⟩,ax⟩
  exact ⟨⟨xy,by omega,by omega⟩,fun p => (opp p.symm).elim,fun _ => yz,fun _ => by omega⟩

theorem Test.finite {t : Int → Nat} (h : Test t) (x : Int) : ∃ m, Cap t x m := by
  obtain ⟨w,p,_⟩ := outgoing h.localInj x 0
  refine ⟨t w,?_⟩
  intro u y s l q
  have sw : side w = side y := by
    have := p.1
    have := q.1
    have := bit x
    have := bit w
    have := bit y
    omega
  exact Nat.lt_of_not_ge (fun ge => h.consistent u y x w q p s l sw ge)

theorem assemble (t : Int → Nat) (h : Test t) : ∃ r, Extension t r := by
  let m (x : Int) := Classical.choose (least (Cap t x) (h.finite x))
  have spec (x : Int) : Cap t x (m x) ∧ ∀ k, Cap t x k → m x ≤ k :=
    Classical.choose_spec (least (Cap t x) (h.finite x))
  let r (x : Int) := 2*(t x + m x) + side x
  have inc (x y : Int) (s : side x = side y) (p : t x < t y) : r x < r y := by
    have le := (spec x).2 (m y) (fun u w su tu e =>
      (spec y).1 u w (su.trans s) (by omega) e)
    unfold r
    omega
  have inj : Function.Injective r := by
    intro x y e
    have s : side x = side y := by
      have := bit x
      have := bit y
      unfold r at e
      omega
    apply h.localInj _ _ s
    by_cases l : t x < t y
    · have := inc x y s l
      omega
    by_cases g : t y < t x
    · have := inc y x s.symm g
      omega
    omega
  have edge (y x : Int) (p : Need t y x) : r y < r x := by
    have a := (spec x).1 x y rfl (Nat.le_refl _) p
    have b : m y ≤ t x := by
      apply (spec y).2
      intro u z su tu q
      have sx : side x = side z := by
        have px := p.1
        have qz := q.1
        have := bit x
        have := bit y
        have := bit z
        omega
      exact Nat.lt_of_not_ge (fun ge => h.consistent x y z u p q sx ge su tu)
    have sy := bit y
    unfold r
    omega
  have valid (x y : Int) (l : r x < r y) : Compatible t x y := by
    intro s
    by_cases e : t x = t y
    · have := h.localInj x y s e
      subst y
      omega
    exact Nat.lt_of_not_ge fun le => Nat.lt_asymm l (inc y x s.symm (by omega))
  refine ⟨r,inj,fun x y s => ⟨fun q => valid x y q s,inc x y s⟩,?_⟩
  intro a b c d ap ab bc cd
  have live : Live t a b c d := ⟨ap,valid _ _ ab,valid _ _ bc,valid _ _ cd⟩
  by_cases u : side a = side b
  · by_cases v : side b = side c
    · by_cases w : side c = side d
      · exact h.ray _ _ _ _ live (u.trans (v.trans w))
      · exact Nat.lt_asymm cd (edge _ _ ⟨Ne.symm w,a,b,c,d,live,.inr (.inr ⟨rfl,rfl⟩)⟩)
    · exact Nat.lt_asymm bc (edge _ _ ⟨Ne.symm v,a,b,c,d,live,.inr (.inl ⟨rfl,rfl⟩)⟩)
  · exact Nat.lt_asymm ab (edge _ _ ⟨Ne.symm u,a,b,c,d,live,.inl ⟨rfl,rfl⟩⟩)

theorem forced {t r : Int → Nat} (h : Extension t r) {x y : Int}
    (p : Need t y x) : r y < r x := by
  obtain ⟨ne,a,b,c,d,⟨ap,ab,bc,cd⟩,jump⟩ := p
  have neq : r x ≠ r y := fun e => ne (congrArg side (h.inj e).symm)
  apply Classical.byContradiction
  intro q
  have l : r x < r y := by omega
  obtain ⟨f,g,k,_⟩ := transitions ap
  rcases jump with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨s,u⟩ := f (Ne.symm ne)
    exact h.free _ _ _ _ ap l ((h.same _ _ s).2 (bc s)) ((h.same _ _ u).2 (cd u))
  · obtain ⟨s,u⟩ := g (Ne.symm ne)
    exact h.free _ _ _ _ ap ((h.same _ _ s).2 (ab s)) l ((h.same _ _ u).2 (cd u))
  · obtain ⟨s,u⟩ := k (Ne.symm ne)
    exact h.free _ _ _ _ ap ((h.same _ _ s).2 (ab s)) ((h.same _ _ u).2 (bc u)) l

theorem necessary {t r : Int → Nat} (h : Extension t r) : Test t := by
  have mono (x y : Int) (s : side x = side y) (l : t x ≤ t y) : r x ≤ r y :=
    Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge l ((h.same _ _ s.symm).1 g))
  refine ⟨fun x y s e => h.inj (Nat.le_antisymm (mono _ _ s (by omega))
    (mono _ _ s.symm (by omega))),?_,?_⟩
  · intro a b c d l e
    obtain ⟨ap,ab,bc,cd⟩ := l
    obtain ⟨u,v,w⟩ := (transitions ap).2.2.2 e
    exact h.free _ _ _ _ ap ((h.same _ _ u).2 (ab u))
      ((h.same _ _ v).2 (bc v)) ((h.same _ _ w).2 (cd w))
  · intro x y z w p q s f u g
    have := forced h p
    have := forced h q
    have := mono _ _ s f
    have := mono _ _ u g
    omega

theorem criterion (t : Int → Nat) : Test t ↔ ∃ r, Extension t r :=
  ⟨assemble t,fun ⟨_,h⟩ => necessary h⟩

/-- Sort an arbitrary injective natural rank, allowing gaps. -/
theorem enumerate (r : Int → Nat) (inj : Function.Injective r) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i = x) ∧
      ∀ i j : Nat, i < j → r (f i) < r (f j) := by
  have ub (n : Nat) (k : Int) : ∃ x, k ≤ x ∧ n ≤ r x := by
    induction n generalizing k with
    | zero => exact ⟨k,by omega,by omega⟩
    | succ n ih =>
      obtain ⟨x,hx,rx⟩ := ih k
      obtain ⟨y,hy,ry⟩ := ih (x+1)
      have ne : r x ≠ r y := fun e => by have := inj e; omega
      by_cases p : n+1 ≤ r x
      · exact ⟨x,hx,p⟩
      exact ⟨y,by omega,by omega⟩
  have pick (n : Nat) : ∃ x, n ≤ r x ∧ ∀ y, n ≤ r y → r x ≤ r y := by
    obtain ⟨x,_,hx⟩ := ub n 0
    obtain ⟨m,⟨y,hy,hm⟩,p⟩ :=
      least (fun m => ∃ y, n ≤ r y ∧ r y = m) ⟨r x,x,hx,rfl⟩
    exact ⟨y,hy,fun z hz => by have := p _ ⟨z,hz,rfl⟩; omega⟩
  let g (n : Nat) := Classical.choose (pick n)
  have spec (n : Nat) : n ≤ r (g n) ∧ ∀ y, n ≤ r y → r (g n) ≤ r y :=
    Classical.choose_spec (pick n)
  let f : Nat → Int := Nat.rec (motive := fun _ => Int) (g 0) (fun _ x => g (r x+1))
  have step (i : Nat) : r (f i) < r (f (i+1)) := (spec _).1
  have inc (i j : Nat) (h : i < j) : r (f i) < r (f j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst i
        exact step j
      exact Nat.lt_trans (ih (by omega)) (step j)
  have lb (i : Nat) : i ≤ r (f i) := by
    induction i with
    | zero => omega
    | succ i ih => have := step i; omega
  refine ⟨f,?_,?_,inc⟩
  · intro i j e
    by_cases p : i < j
    · have := inc i j p
      rw [e] at this
      omega
    by_cases q : j < i
    · have := inc j i q
      rw [e] at this
      omega
    omega
  · intro x
    obtain ⟨i,hi,m⟩ := least (fun i => r x ≤ r (f i)) ⟨r x,lb _⟩
    refine ⟨i,inj (Nat.le_antisymm ?_ hi)⟩
    cases i with
    | zero => exact (spec 0).2 x (by omega)
    | succ i =>
      have l : r (f i)+1 ≤ r x := by
        by_cases p : r x ≤ r (f i)
        · have := m i p
          omega
        omega
      exact (spec _).2 x l

theorem permutation (t : Int → Nat) (test : Test t) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i = x) ∧
      (∀ i j, i < j → side (f i) = side (f j) → t (f i) < t (f j)) ∧
      ∀ i j k l, i < j → j < k → k < l → ¬AP (f i) (f j) (f k) (f l) := by
  obtain ⟨r,h⟩ := assemble t test
  obtain ⟨f,inj,onto,lt⟩ := enumerate r h.inj
  exact ⟨f,inj,onto,fun i j q s => (h.same _ _ s).1 (lt _ _ q),
    fun i j k l a b c ap => h.free _ _ _ _ ap (lt i j a) (lt j k b) (lt k l c)⟩

#print axioms outgoing
#print axioms criterion
#print axioms permutation
end Erdos195.Merge
