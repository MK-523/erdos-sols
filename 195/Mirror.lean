import Merge

/-!
Reflected copies of the same ray order. An arbitrary avoiding merge
exists exactly when the folded ranks avoid weakly increasing four-term
progressions. In that case sorting by doubled rank, with the negative
point of each pair first, gives an explicit adjacent-pair enumeration.
-/
namespace Erdos195.Mirror
open Erdos195.Merge

def flip (x : Int) : Int := -1-x
def radius (x : Int) : Nat := (2*x+1).natAbs
def folded (p : Nat → Nat) (x : Int) : Nat := p (radius x)
def Reflected (t : Int → Nat) : Prop := ∀ x, t (flip x) = t x
def Local (t : Int → Nat) : Prop := ∀ x y, side x = side y → t x = t y → x = y

def WeakFree (t : Int → Nat) : Prop :=
  ∀ a b c d, AP a b c d → t a ≤ t b → t b ≤ t c → t c ≤ t d → False

def pairRank (t : Int → Nat) (x : Int) : Nat := 2*t x + side x

structure Listing (t : Int → Nat) (f : Nat → Int) : Prop where
  inj : Function.Injective f
  onto : ∀ x, ∃ i, f i = x
  same : ∀ i j, i < j → side (f i) = side (f j) → t (f i) < t (f j)
  clean : ∀ i j k l, i < j → j < k → k < l → ¬AP (f i) (f j) (f k) (f l)

def Adjacent (f : Nat → Int) : Prop :=
  ∀ i, f (2*i) < 0 ∧ f (2*i+1) = flip (f (2*i))

theorem invol (x : Int) : flip (flip x) = x := by unfold flip; omega

theorem switched (x : Int) : side (flip x) + side x = 1 := by
  unfold side flip
  split <;> split <;> omega

theorem reflected (p : Nat → Nat) : Reflected (folded p) := by
  intro x
  unfold folded radius flip
  congr 1
  omega

theorem local_fold {p : Nat → Nat} (hp : Function.Injective p) : Local (folded p) := by
  intro x y e q
  have := hp q
  unfold radius at this
  unfold side at e
  split at e <;> split at e <;> omega

theorem flip_need {t : Int → Nat} (sym : Reflected t) {x y : Int} (n : Need t y x) :
    Need t (flip y) (flip x) := by
  have opp (a b : Int) : side (flip a) = side (flip b) → side a = side b := by
    have := switched a
    have := switched b
    omega
  have comp (a b : Int) (h : Compatible t a b) : Compatible t (flip a) (flip b) := by
    intro e
    rw [sym a,sym b]
    exact h (opp _ _ e)
  obtain ⟨ne,a,b,c,d,⟨⟨ab,ac,bd⟩,u,v,w⟩,cross⟩ := n
  have ap : AP (flip a) (flip b) (flip c) (flip d) := by
    unfold AP flip
    omega
  refine ⟨fun e => ne (opp _ _ e),flip a,flip b,flip c,flip d,
    ⟨ap,comp _ _ u,comp _ _ v,comp _ _ w⟩,?_⟩
  rcases cross with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

/-- The reflected crossing forces the opposite comparison if the
boundary pair is weakly increasing, including the equal-rank case. -/
theorem crossing {t : Int → Nat} (sym : Reflected t) (test : Test t)
    {x y : Int} (n : Need t y x) : t y < t x := by
  have ne := n.1
  have := switched x
  have := switched y
  exact Nat.lt_of_not_ge fun le => test.consistent x y (flip y) (flip x)
    n (flip_need sym n) (by omega) (by rw [sym y]; exact le)
    (by omega) (by rw [sym x]; exact le)

theorem weak_of_test {t : Int → Nat} (sym : Reflected t) (test : Test t) :
    WeakFree t := by
  have rank (x y : Int) (ne : x ≠ y) (le : t x ≤ t y) : Compatible t x y := by
    intro eq
    have diff : t x ≠ t y := fun e => ne (test.localInj x y eq e)
    omega
  intro a b c d ap ab bc cd
  have xy := ap.1
  have yz := ap.2.1
  have zw := ap.2.2
  have l : Live t a b c d :=
    ⟨ap,rank _ _ xy ab,rank _ _ (by omega) bc,rank _ _ (by omega) cd⟩
  have u : side a = side b := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_ge ab (crossing sym test
      ⟨Ne.symm ne,a,b,c,d,l,.inl ⟨rfl,rfl⟩⟩)
  have v : side b = side c := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_ge bc (crossing sym test
      ⟨Ne.symm ne,a,b,c,d,l,.inr (.inl ⟨rfl,rfl⟩)⟩)
  have w : side c = side d := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_ge cd (crossing sym test
      ⟨Ne.symm ne,a,b,c,d,l,.inr (.inr ⟨rfl,rfl⟩)⟩)
  exact test.ray _ _ _ _ l (u.trans (v.trans w))

/-- Any way of ordering the two points within each pair works. -/
theorem refine_weak {t r : Int → Nat} (loc : Local t) (w : WeakFree t)
    (inj : Function.Injective r) (inc : ∀ x y, t x < t y → r x < r y) :
    Extension t r := by
  have mono (x y : Int) (h : r x < r y) : t x ≤ t y :=
    Nat.le_of_not_gt (fun e => Nat.lt_asymm h (inc _ _ e))
  refine ⟨inj,fun x y e => ⟨?_,inc _ _⟩,?_⟩
  · intro h
    have := mono _ _ h
    have diff : t x ≠ t y := fun p => Nat.lt_irrefl _ ((loc _ _ e p) ▸ h)
    omega
  · intro a b c d ap ab bc cd
    exact w _ _ _ _ ap (mono _ _ ab) (mono _ _ bc) (mono _ _ cd)

theorem pair_extension {t : Int → Nat} (loc : Local t) (w : WeakFree t) :
    Extension t (pairRank t) := by
  apply refine_weak loc w
  · intro x y e
    have := bit x
    have := bit y
    unfold pairRank at e
    exact loc x y (by omega) (by omega)
  · intro x y h
    have := bit x
    unfold pairRank
    omega

theorem rank_iff {t : Int → Nat} (sym : Reflected t) (loc : Local t) :
    (∃ r, Extension t r) ↔ WeakFree t :=
  ⟨fun ⟨_,e⟩ => weak_of_test sym (necessary e),fun w => ⟨_,pair_extension loc w⟩⟩

theorem pair_iff {t : Int → Nat} (sym : Reflected t) (loc : Local t) :
    WeakFree t ↔ Extension t (pairRank t) :=
  ⟨pair_extension loc,fun e => weak_of_test sym (necessary e)⟩

theorem listing_rank {t : Int → Nat} {f : Nat → Int} (l : Listing t f) :
    ∃ r, Extension t r := by
  let r (x : Int) := Classical.choose (l.onto x)
  have fr (x : Int) : f (r x) = x := Classical.choose_spec (l.onto x)
  have inj : Function.Injective r := by
    intro x y e
    exact (fr x).symm.trans ((congrArg f e).trans (fr y))
  have inc (x y : Int) (s : side x = side y) (h : r x < r y) : t x < t y := by
    have q := l.same _ _ h (by rw [fr,fr]; exact s)
    rw [fr,fr] at q
    exact q
  refine ⟨r,inj,fun x y s => ⟨inc x y s,?_⟩,?_⟩
  · intro h
    rcases Nat.lt_trichotomy (r x) (r y) with q|q|q
    · exact q
    · have e := inj q
      subst y
      omega
    · exact False.elim (Nat.lt_asymm h (inc _ _ s.symm q))
  · intro a b c d ap ab bc cd
    exact l.clean _ _ _ _ ab bc cd (by rw [fr,fr,fr,fr]; exact ap)

/-- Sorting a possibly gapped pair rank still makes partners adjacent. -/
theorem adjacent_sorted {t : Int → Nat} (sym : Reflected t) {f : Nat → Int}
    (inj : Function.Injective f) (onto : ∀ x, ∃ i, f i = x)
    (inc : ∀ i j, i < j → pairRank t (f i) < pairRank t (f j)) : Adjacent f := by
  have next (i : Nat) (neg : f i < 0) : f (i+1) = flip (f i) := by
    obtain ⟨j,e⟩ := onto (flip (f i))
    have s : side (f i) = 0 := by unfold side; split <;> omega
    have k := switched (f i)
    have eq : pairRank t (f j) = pairRank t (f i) + 1 := by
      rw [e]
      unfold pairRank
      rw [sym (f i)]
      omega
    have q : i < j := by
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact h
      · subst j
        omega
      · have := inc _ _ h
        omega
    have ji : j = i+1 := by
      by_cases p : i+1 < j
      · have := inc i (i+1) (by omega)
        have := inc _ _ p
        omega
      omega
    rw [←ji,e]
  have prev (i : Nat) (pos : 0 ≤ f i) : ∃ j, j+1 = i ∧ f j < 0 := by
    obtain ⟨j,e⟩ := onto (flip (f i))
    have neg : f j < 0 := by rw [e]; unfold flip; omega
    have q := next j neg
    rw [e,invol] at q
    exact ⟨j,inj q,neg⟩
  have even (i : Nat) : f (2*i) < 0 := by
    induction i with
    | zero =>
      apply Int.lt_of_not_ge
      intro p
      obtain ⟨j,e,_⟩ := prev _ p
      omega
    | succ i ih =>
      apply Int.lt_of_not_ge
      intro p
      obtain ⟨j,e,neg⟩ := prev _ p
      rw [show j=2*i+1 by omega,next _ ih] at neg
      unfold flip at neg
      omega
  exact fun i => ⟨even i,next _ (even i)⟩

theorem adjacent_of_weak {t : Int → Nat} (sym : Reflected t) (loc : Local t)
    (w : WeakFree t) : ∃ f, Listing t f ∧ Adjacent f := by
  have h := pair_extension loc w
  obtain ⟨f,inj,onto,inc⟩ := enumerate (pairRank t) h.inj
  refine ⟨f,⟨inj,onto,?_,?_⟩,adjacent_sorted sym inj onto inc⟩
  · exact fun i j q e => (h.same _ _ e).1 (inc i j q)
  · exact fun i j k l a b c ap => h.free _ _ _ _ ap (inc i j a) (inc j k b) (inc k l c)

/-- Arbitrary reflected merges, weak avoidance, and adjacent-pair
enumerations are equivalent. -/
theorem mirror {t : Int → Nat} (sym : Reflected t) (loc : Local t) :
    ((∃ f, Listing t f) ↔ WeakFree t) ∧
    (WeakFree t ↔ ∃ f, Listing t f ∧ Adjacent f) := by
  have necessary' : (∃ f, Listing t f) → WeakFree t :=
    fun ⟨_,l⟩ => (rank_iff sym loc).1 (listing_rank l)
  exact ⟨⟨necessary',fun w =>
    let ⟨f,l,_⟩ := adjacent_of_weak sym loc w
    ⟨f,l⟩⟩,⟨adjacent_of_weak sym loc,fun ⟨f,l,_⟩ => necessary' ⟨f,l⟩⟩⟩

theorem folded_criterion (p : Nat → Nat) (hp : Function.Injective p) :
    ((∃ f, Listing (folded p) f) ↔ WeakFree (folded p)) ∧
    (WeakFree (folded p) ↔ ∃ f, Listing (folded p) f ∧ Adjacent f) :=
  mirror (reflected p) (local_fold hp)

/-- The only extra restrictions from ties are bent triples of radii
r, 3r, 5r. This is their form in integer coordinates. -/
def Bent (t : Int → Nat) : Prop :=
  ∀ y, ¬(t y < t (3*y+1) ∧ t (3*y+1) < t (5*y+2)) ∧
       ¬(t (5*y+2) < t (3*y+1) ∧ t (3*y+1) < t y)

theorem equal_flip {t : Int → Nat} (sym : Reflected t) (loc : Local t)
    {x y : Int} (ne : x ≠ y) (eq : t x = t y) : x = flip y := by
  have s : side x ≠ side y := fun p => ne (loc x y p eq)
  have := switched y
  have := bit x
  exact loc _ _ (by omega) (eq.trans (sym y).symm)

theorem strict_bent {t : Int → Nat} (sym : Reflected t) (loc : Local t) :
    WeakFree t ↔ Avoid t ∧ Bent t := by
  constructor
  · intro w
    refine ⟨fun a b c d ap ab bc cd => w _ _ _ _ ap (by omega) (by omega) (by omega),?_⟩
    intro y
    have eq := sym y
    constructor
    · rintro ⟨u,v⟩
      have ap : AP (flip y) y (3*y+1) (5*y+2) := by unfold AP flip; omega
      exact w _ _ _ _ ap (by omega) (by omega) (by omega)
    · rintro ⟨u,v⟩
      have ap : AP (5*y+2) (3*y+1) y (flip y) := by unfold AP flip; omega
      exact w _ _ _ _ ap (by omega) (by omega) (by omega)
  · rintro ⟨free,bent⟩ a b c d ap ab bc cd
    obtain ⟨diff,ac,bd⟩ := ap
    have mid : t b ≠ t c := by
      intro eq
      have e := equal_flip sym loc (by omega : b ≠ c) eq
      have ad : a = flip d := by unfold flip at *; omega
      have ta : t a = t d := by rw [ad,sym d]
      have k := equal_flip sym loc diff (by omega)
      unfold flip at e k
      omega
    by_cases f : t a = t b
    · have e := equal_flip sym loc diff f
      unfold flip at e
      have ne : t c ≠ t d := by
        intro g
        have z := equal_flip sym loc (by omega : c ≠ d) g
        unfold flip at z
        omega
      have bad := (bent b).1
      rw [show 3*b+1=c by omega,show 5*b+2=d by omega] at bad
      exact bad ⟨by omega,by omega⟩
    by_cases g : t c = t d
    · have e := equal_flip sym loc (by omega : c ≠ d) g
      unfold flip at e
      have bad := (bent c).2
      rw [show 3*c+1=b by omega,show 5*c+2=a by omega] at bad
      exact bad ⟨by omega,by omega⟩
    exact free _ _ _ _ ⟨diff,ac,bd⟩ (by omega) (by omega) (by omega)

def OddBent (p : Nat → Nat) : Prop :=
  ∀ r, r%2=1 → ¬(p r < p (3*r) ∧ p (3*r) < p (5*r)) ∧
                 ¬(p (5*r) < p (3*r) ∧ p (3*r) < p r)

theorem bent_iff (p : Nat → Nat) : Bent (folded p) ↔ OddBent p := by
  have three (y : Int) : radius (3*y+1) = 3*radius y := by unfold radius; omega
  have five (y : Int) : radius (5*y+2) = 5*radius y := by unfold radius; omega
  constructor
  · intro b r odd
    let y : Int := (r : Int)/2
    have ry : radius y = r := by unfold radius y; omega
    have k := b y
    unfold folded at k
    rw [three,five,ry] at k
    exact k
  · intro b y
    unfold folded
    rw [three,five]
    exact b _ (by unfold radius; omega)

theorem folded_test (p : Nat → Nat) (hp : Function.Injective p) :
    (∃ f, Listing (folded p) f) ↔ Avoid (folded p) ∧ OddBent p := by
  rw [(folded_criterion p hp).1,strict_bent (reflected p) (local_fold hp),bent_iff]

#print axioms pair_iff
#print axioms mirror
#print axioms folded_criterion
#print axioms folded_test
end Erdos195.Mirror
