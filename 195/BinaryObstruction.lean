import Std

/-!
Binary splitting obstruction for the finite extension condition.
The nonnegative integers are modeled by nonnegative values of Int.
Only the comparison across the two children of each node is used.
-/
namespace Erdos195.Binary
set_option maxHeartbeats 2000000

/-- Maps obtained by a succession of parity restrictions and tail shifts. -/
inductive Dyadic : (Int → Int) → Prop
  | base : Dyadic (fun x => x)
  | step {f : Int → Int} (hf : Dyadic f) (u : Int) (hu : 0 ≤ u) :
    Dyadic (fun x => 2 * f x + u)

/-- One child has priority at every binary node, including after any tail shift. -/
def BinaryOrder (lt : Int → Int → Prop) : Prop :=
  ∀ f, Dyadic f → ∃ r : Int, (r = 0 ∨ r = 1) ∧
    ∀ a b : Int, 0 ≤ a → 0 ≤ b → a % 2 = r → b % 2 ≠ r → lt (f a) (f b)

/-- An ordered pair must already have the third or fourth term in the set
whenever the fourth term is nonnegative. -/
def Covered (P : Int → Prop) (lt : Int → Int → Prop) : Prop :=
  ∀ a b : Int, 0 ≤ a → 0 ≤ b → P a → P b → lt a b → 0 ≤ 3*b-2*a →
    P (2*b-a) ∨ P (3*b-2*a)

def Split (P : Int → Prop) (r : Int) : Prop :=
  ∀ a b : Int, 0 ≤ a → 0 ≤ b → P a → P b → a % 2 = r → b % 2 ≠ r →
    0 ≤ 3*b-2*a → P (2*b-a) ∨ P (3*b-2*a)

def Valid (P : Int → Prop) : Prop :=
  ∃ lt, BinaryOrder lt ∧ Covered P lt

theorem Valid.sub {P : Int → Prop} (hp : Valid P) (u : Int) (hu : 0 ≤ u) :
    Valid (fun x => P (2*x+u)) := by
  obtain ⟨lt,hlt,hc⟩ := hp
  refine ⟨fun a b => lt (2*a+u) (2*b+u), ?_, ?_⟩
  · intro f hf
    exact hlt _ (Dyadic.step hf u hu)
  · intro a b ha hb pa pb hab hd
    have h := hc (2*a+u) (2*b+u) (by omega) (by omega) pa pb hab (by omega)
    rw [show 2*(2*b+u)-(2*a+u)=2*(2*b-a)+u by omega,
        show 3*(2*b+u)-2*(2*a+u)=2*(3*b-2*a)+u by omega] at h
    exact h

theorem Valid.split {P : Int → Prop} (hp : Valid P) :
    ∃ r : Int, (r = 0 ∨ r = 1) ∧ Split P r := by
  obtain ⟨lt,hlt,hc⟩ := hp
  obtain ⟨r,hr,h⟩ := hlt _ Dyadic.base
  exact ⟨r,hr, fun a b ha hb pa pb ea eb =>
    hc a b ha hb pa pb (h a b ha hb ea eb)⟩

def Mixed (X Y : Int → Prop) (d : Int) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → X x → Y y → 0 ≤ 3*y-2*x+d →
    X (2*y-x+d) ∨ Y (3*y-2*x+d)

theorem Split.mixed {P : Int → Prop} {r : Int} (hp : Split P r) (hr : r=0 ∨ r=1) :
    Mixed (fun x => P (2*x+r)) (fun y => P (2*y+(1-r))) (1-2*r) := by
  intro x y hx hy px py h
  have a := hp (2*x+r) (2*y+(1-r)) (by omega) (by omega) px py
    (by omega) (by omega) (by omega)
  rw [show 2*(2*y+(1-r))-(2*x+r)=2*(2*y-x+(1-2*r))+r by omega,
      show 3*(2*y+(1-r))-2*(2*x+r)=2*(3*y-2*x+(1-2*r))+(1-r) by omega] at a
  exact a

def Interval (P : Int → Prop) (l h : Int) : Prop :=
  ∀ x, l ≤ x → x ≤ h → P x

theorem Interval.join {P : Int → Prop} {l a b h : Int}
    (p : Interval P l a) (q : Interval P b h) (hgap : b ≤ a+1) :
    Interval P l h := by
  intro x u v
  by_cases hx : x ≤ a
  · exact p x u hx
  · exact q x (by omega) v

theorem Interval.cut {P : Int → Prop} {l h a b : Int}
    (p : Interval P l h) (lo : l ≤ a) (hi : b ≤ h) : Interval P a b :=
  fun x u v => p x (by omega) (by omega)

def Run (P : Int → Prop) := ∃ u : Int, 0 ≤ u ∧ Interval P u (u+9)

theorem Interval.run {P : Int → Prop} {l h : Int} (p : Interval P l h)
    (lo : 0 ≤ l) (hi : l+9 ≤ h) : Run P :=
  ⟨l,lo,p.cut (by omega) hi⟩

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

/-- B is the largest element of the nonpreferred child inside Y. -/
structure Peak (Y : Int → Prop) (B : Int) : Prop where
  atB : Y B
  bound : ∀ x, Y x → x%2 = B%2 → x ≤ B
  fork : B%2 = 0 → Y 5 ∨ Y 6
  reflects : ∀ i, 0 ≤ i → i < B → Y i → i%2 ≠ B%2 → Y (2*B-i)

theorem getPeak {Y : Int → Prop} (v : Valid Y) (a : Interval Y 0 4)
    (n : Nat) (bound : ∀ x, Y x → x ≤ (n : Int)) : ∃ B, 3 ≤ B ∧ Peak Y B := by
  obtain ⟨r,hr,sp⟩ := v.split
  let Q := fun i : Int => Y i ∧ i%2 ≠ r
  have q : Q (3+r) := ⟨a _ (by omega) (by omega), by omega⟩
  obtain ⟨B,⟨pB,bB⟩,mx⟩ := largest Q n ⟨_, by omega, q⟩ (fun i hi => bound i hi.1)
  have hB := mx _ q
  refine ⟨B,by omega,pB,fun x px hx => mx x ⟨px,by omega⟩,?_,?_⟩
  · intro even
    exact sp 3 4 (by omega) (by omega) (a _ (by omega) (by omega))
      (a _ (by omega) (by omega)) (by omega) (by omega) (by omega)
  intro i hi il pi ei
  rcases sp i B hi (by omega) pi pB (by omega) bB (by omega) with e|e
  · exact e
  · have := mx (3*B-2*i) ⟨e,by omega⟩
    omega

section
variable {X Y : Int → Prop} {B d : Int}

theorem Peak.force (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (x t : Int) (hx : 0 ≤ x) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (px : X x) (pt : Y t) (et : t%2 ≠ B%2) (h : B < 3*t-2*x+d) :
    X (2*t-x+d) := by
  rcases m x t hx ht px pt (by omega) with a|a
  · exact a
  · have := p.bound _ a (by omega)
    omega

theorem Peak.band (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (a : Interval X 0 4) (hB : 0 ≤ B) (t k : Int) (ht : 0 ≤ t)
    (pt : Y t) (et : t%2 ≠ B%2) (hk : k ≤ 4) (h : B < 3*t-2*k+d) :
    Interval X (2*t-k+d) (2*t+d) := by
  intro z hz gz
  have hz' := p.force m hd (2*t+d-z) t (by omega) ht hB (a _ (by omega) (by omega))
    pt et (by omega)
  rwa [show 2*t-(2*t+d-z)+d = z by omega] at hz'

theorem Peak.block (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (a : Interval X 0 4) (b : Interval Y 0 4)
    (hB : 3 ≤ B) (i k : Int) (hi : 0 ≤ i) (gi : i ≤ 4)
    (il : i < B) (ei : i%2 ≠ B%2) (hk : k ≤ 4) (h : B < 3*(2*B-i)-2*k+d) :
    Interval X (2*(2*B-i)-k+d) (2*(2*B-i)+d) :=
  p.band m hd a (by omega) (2*B-i) k (by omega) (p.reflects i hi il (b _ hi gi) ei)
    (by omega) hk h

theorem obstructionSmall (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (a : Interval X 0 4) (b : Interval Y 0 4) (hB : 3 ≤ B) (gB : B ≤ 4) :
    Run X := by
  have h := p.block m hd a b hB
  rcases show B = 3 ∨ B = 4 by omega with rfl|rfl
  · rcases hd with rfl|rfl
    · have h2 := h 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h0 := h 0 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ((a.join h2 (by omega)).join h0 (by omega)).run (by omega) (by omega)
    · have h2 := h 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h0 := h 0 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ((a.join h2 (by omega)).join h0 (by omega)).run (by omega) (by omega)
  · have h3 := h 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 := h 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases hd with rfl|rfl
    · exact ((a.join h3 (by omega)).join h1 (by omega)).run (by omega) (by omega)
    · have e := p.band m (Or.inr rfl) a (by omega) 3 2 (by omega)
        (b _ (by omega) (by omega)) (by omega) (by omega) (by omega)
      exact (((a.join e (by omega)).join h3 (by omega)).join h1 (by omega)).run
        (by omega) (by omega)

theorem obstructionOdd (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (a : Interval X 0 4) (b : Interval Y 0 4) (hB : 5 ≤ B) (odd : B%2=1) :
    Run X := by
  have h := p.block m hd a b (by omega)
  have h4 := h 4 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := h 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h0 := h 0 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ((h4.join h2 (by omega)).join h0 (by omega)).run (by omega) (by omega)

theorem obstructionEven (p : Peak Y B) (m : Mixed X Y d) (hd : d = -1 ∨ d = 1)
    (a : Interval X 0 4) (b : Interval Y 0 4) (hB : 6 ≤ B) (even : B%2=0)
    (v : Valid X) : Run X := by
  have h := p.block m hd a b (by omega)
  have h3 := h 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 := h 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have band := h3.join h1 (by omega)
  have more : X (4*B-11+d) → Run X := by
    intro e
    have lo : Interval X (4*B-11+d) (4*B-11+d) := by
      intro i u w
      rwa [show i = 4*B-11+d by omega]
    exact (lo.join band (by omega)).run (by omega) (by omega)
  by_cases x5 : X 5
  · apply more
    have t3 := p.reflects 3 (by omega) (by omega) (b _ (by omega) (by omega)) (by omega)
    have e := p.force m hd 5 (2*B-3) (by omega) (by omega) (by omega) x5 t3
      (by omega) (by omega)
    rwa [show 4*B-11+d = 2*(2*B-3)-5+d by omega]
  by_cases x9 : X 9
  · apply more
    have t1 := p.reflects 1 (by omega) (by omega) (b _ (by omega) (by omega)) (by omega)
    have e := p.force m hd 9 (2*B-1) (by omega) (by omega) (by omega) x9 t1
      (by omega) (by omega)
    rwa [show 4*B-11+d = 2*(2*B-1)-9+d by omega]
  by_cases y5 : Y 5
  · have t5 := p.reflects 5 (by omega) (by omega) y5 (by omega)
    have lo := p.band m hd a (by omega) (2*B-5) 4 (by omega) t5
      (by omega) (by omega) (by omega)
    exact (lo.join band (by omega)).run (by omega) (by omega)
  exfalso
  rcases hd with rfl|rfl
  · have y6 := (p.fork even).resolve_left y5
    have x6 : ¬ X 6 := by
      intro e
      have contradiction : X 5 ∨ Y 5 := m 6 6 (by omega) (by omega) e y6 (by omega)
      exact y5 (contradiction.resolve_left x5)
    obtain ⟨r,hr,sp⟩ := v.split
    rcases hr with rfl|rfl
    · have bad : X 6 ∨ X 9 := sp 0 3 (by omega) (by omega)
        (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
        (by omega) (by omega) (by omega)
      exact x9 (bad.resolve_left x6)
    · have bad : X 5 ∨ X 6 := sp 3 4 (by omega) (by omega)
        (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
        (by omega) (by omega) (by omega)
      exact x6 (bad.resolve_left x5)
  · have bad : X 5 ∨ Y 5 := m 4 4 (by omega) (by omega)
      (a _ (by omega) (by omega)) (b _ (by omega) (by omega)) (by omega)
    exact y5 (bad.resolve_left x5)

theorem forceRun (vx : Valid X) (vy : Valid Y) (m : Mixed X Y d)
    (hd : d = -1 ∨ d = 1) (a : Interval X 0 4) (b : Interval Y 0 4)
    (n : Nat) (bound : ∀ y, Y y → y ≤ (n : Int)) : Run X := by
  obtain ⟨B,hB,p⟩ := getPeak vy b n bound
  by_cases small : B ≤ 4
  · exact obstructionSmall p m hd a b hB small
  by_cases odd : B%2=1
  · exact obstructionOdd p m hd a b (by omega) odd
  · exact obstructionEven p m hd a b (by omega) (by omega) vx
end

/-- No bounded binary-ordered set can cover the first ten nonnegative
integers and meet the ordered-pair extension condition. -/
theorem no_ten (n : Nat) (P : Int → Prop) (hp : Valid P) (a : Interval P 0 9)
    (bound : ∀ z, P z → z ≤ (n : Int)) : False := by
  induction n generalizing P with
  | zero =>
    have := bound 9 (a _ (by omega) (by omega))
    omega
  | succ n ih =>
    obtain ⟨r,hr,sp⟩ := hp.split
    have x := hp.sub r (by omega)
    have y := hp.sub (1-r) (by omega)
    have run := forceRun x y (sp.mixed hr) (by omega)
      (fun i u v => a _ (by omega) (by omega)) (fun i u v => a _ (by omega) (by omega))
      (n+1) (fun i pi => by have := bound _ pi; omega)
    obtain ⟨u,hu,block⟩ := run
    apply ih _ (hp.sub (2*u+r) (by omega))
    · intro i hi gi
      have := block (i+u) (by omega) (by omega)
      change P (2*(i+u)+r) at this
      rwa [show 2*i+(2*u+r) = 2*(i+u)+r by omega]
    · intro i pi
      have := bound _ pi
      omega

#print axioms no_ten
end Erdos195.Binary

namespace Erdos195.Binary
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev CompareBits := Int → Int → Bool

def Flex (L : CompareBits) : Prop :=
  ∀ f, Dyadic f → ∀ u : Int, 0 ≤ u → ∃ r : Int, (r=0 ∨ r=1) ∧
    ∀ a b : Int, 0 ≤ a → 0 ≤ b → a%2=r → b%2 ≠ r → L (f a+u) (f b+u) = true

def branch (r : Int) (L R : CompareBits) : CompareBits := fun a b =>
  if a%2 = b%2 then
    if a%2 = 0 then L (a/2) (b/2) else R (a/2) (b/2)
  else decide (a%2 = r)

theorem Flex.branching {L R : CompareBits} (l : Flex L) (q : Flex R)
    (r : Int) (hr : r=0 ∨ r=1) : Flex (branch r L R) := by
  intro f hf u hu
  cases hf with
  | base =>
    refine ⟨(r-u)%2,by omega,?_⟩
    intro a b _ _ ea eb
    simp only [branch]
    rw [if_neg (by omega)]
    exact decide_eq_true (by omega)
  | @step g hg v hv =>
    by_cases e : (v+u)%2=0
    · obtain ⟨s,hs,h⟩ := l g hg ((v+u)/2) (by omega)
      refine ⟨s,hs,?_⟩
      intro a b ha hb ea eb
      simp only [branch]
      rw [if_pos (by omega), if_pos (by omega),
          show (2*g a+v+u)/2 = g a+(v+u)/2 by omega,
          show (2*g b+v+u)/2 = g b+(v+u)/2 by omega]
      exact h a b ha hb ea eb
    · obtain ⟨s,hs,h⟩ := q g hg ((v+u)/2) (by omega)
      refine ⟨s,hs,?_⟩
      intro a b ha hb ea eb
      simp only [branch]
      rw [if_pos (by omega), if_neg (by omega),
          show (2*g a+v+u)/2 = g a+(v+u)/2 by omega,
          show (2*g b+v+u)/2 = g b+(v+u)/2 by omega]
      exact h a b ha hb ea eb

/-- For distinct support points the first five binary digits suffice. -/
def stopBits : CompareBits := fun _ _ => true
def bit4 : CompareBits := branch 1 stopBits stopBits
def bit3 : CompareBits := branch 1 bit4 bit4
def bit3alt : CompareBits := branch 0 bit4 bit4
def bit2 : CompareBits := branch 1 bit3 bit3
def bit2alt : CompareBits := branch 1 bit3alt bit3
def bit1 : CompareBits := branch 1 bit2 bit2
def bit1even : CompareBits := branch 1 bit2 bit2alt
def cmp : CompareBits := branch 0 bit1even bit1

theorem cmp_flex : Flex cmp := by
  have s : Flex stopBits := fun _ _ _ _ => ⟨0,Or.inl rfl,fun _ _ _ _ _ _ => rfl⟩
  have a : Flex bit4 := s.branching s 1 (Or.inr rfl)
  have b : Flex bit3 := a.branching a 1 (Or.inr rfl)
  have c : Flex bit3alt := a.branching a 0 (Or.inl rfl)
  have d : Flex bit2 := b.branching b 1 (Or.inr rfl)
  have e : Flex bit2alt := c.branching b 1 (Or.inr rfl)
  have f : Flex bit1 := d.branching d 1 (Or.inr rfl)
  have g : Flex bit1even := d.branching e 1 (Or.inr rfl)
  exact g.branching f 0 (Or.inl rfl)

def member (x : Int) : Bool :=
  decide (0 ≤ x ∧ (x ≤ 8 ∨ x = 10 ∨ x = 12 ∨ x = 14 ∨ x = 18 ∨ x = 22 ∨ x = 30))

def checked (a b : Int) : Bool :=
  !(member a && member b && cmp a b && decide (0 ≤ 3*b-2*a)) ||
  member (2*b-a) || member (3*b-2*a)

theorem checked_all : ∀ i j : Fin 31, checked i.val j.val = true := by
  decide +kernel

theorem Dyadic.injective {f : Int → Int} (hf : Dyadic f) :
    ∀ i j, f i = f j → i = j := by
  induction hf with
  | base => intro i j he; exact he
  | @step g hg v hv ih =>
    intro i j he
    change 2 * g i + v = 2 * g j + v at he
    exact ih i j (by omega)

def sample : List Int := [30,14,22,6,18,2,10,12,4,8,0,7,3,5,1]

theorem sample_order :
    sample.Pairwise (fun a b => a ≠ b ∧ cmp a b = true ∧ cmp b a = false) := by
  decide +kernel

theorem nine : ∃ P : Int → Prop, Valid P ∧ Interval P 0 8 ∧ (∀ x, P x → x ≤ 30) := by
  have bd : ∀ i : Int, member i = true → i ≤ 30 := by
    intro i hi
    simp only [member, decide_eq_true_eq] at hi
    omega
  refine ⟨fun x => member x = true, ⟨fun a b => a ≠ b ∧ cmp a b = true, ?_, ?_⟩, ?_, bd⟩
  · intro f hf
    obtain ⟨r,hr,h⟩ := cmp_flex f hf 0 (by omega)
    refine ⟨r,hr,?_⟩
    intro a b ha hb ea eb
    refine ⟨fun e => ?_,?_⟩
    · have := hf.injective a b e
      omega
    · simpa using h a b ha hb ea eb
  · intro a b ha hb pa pb e h
    have ba := bd a pa
    have bb := bd b pb
    have z := checked_all ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
    change checked (↑a.toNat) (↑b.toNat) = true at z
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at z
    change member a = true at pa
    change member b = true at pb
    obtain ⟨_,e⟩ := e
    change cmp a b = true at e
    have nge : ¬3*b < 2*a := by omega
    simpa [checked,pa,pb,e,h,nge] using z
  · intro i hi gi
    change member i = true
    simp [member,hi,gi]

#print axioms sample_order
#print axioms nine
end Erdos195.Binary
