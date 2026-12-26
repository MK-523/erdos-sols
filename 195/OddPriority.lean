import Std

/-!
No nonconstant priority of odd period, even for just two narrow bands
of outward comparisons on the nonnegative integers.
-/
namespace Erdos195.OddPriority
set_option maxHeartbeats 1000000

def RayInj (t : Int → Nat) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → t x = t y → x = y

def Four (t : Int → Nat) : Prop :=
  ∃ a b c d, 0 ≤ a ∧ a < b ∧ a+c=2*b ∧ b+d=2*c ∧ t a < t b ∧ t b < t c ∧ t c < t d

/-- Priorities are only enforced near doubling and near a factor of 3/2. -/
def Bands (t : Int → Nat) (p : Int → Int) (q N : Int) : Prop :=
  ∀ x y, N ≤ x → x < y → p x < p y →
    ((0 ≤ 2*x-y ∧ 2*x-y < 2*q) ∨ (0 ≤ 3*x-2*y ∧ 3*x-2*y < q)) →
    t x < t y

def Period (p : Int → Int) (q : Int) : Prop := ∀ x k, p (x+k*q) = p x

theorem interval_bound (t : Int → Nat) (l : Int) (n : Nat) :
    ∃ K, ∀ x, l ≤ x → x < l+(n : Int) → t x < K := by
  induction n with
  | zero => exact ⟨0,fun x a b => by omega⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨max K (t (l+n)+1),?_⟩
    intro x a b
    by_cases e : x=l+n
    · rw [e]; omega
    have := hK x a (by omega)
    omega

theorem rank_bound {t : Int → Nat} (inj : RayInj t) (k : Nat) :
    ∃ N : Int, ∀ z, 0 ≤ z → t z < k → z < N := by
  induction k with
  | zero => exact ⟨0,fun z _ h => by omega⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases e : ∃ z, 0 ≤ z ∧ t z = k
    · obtain ⟨z,hz,a⟩ := e
      refine ⟨max N (z+1),?_⟩
      intro w hw b
      by_cases c : t w < k
      · have := hN w hw c
        omega
      have := inj w z hw hz (by omega)
      omega
    refine ⟨N,?_⟩
    intro w hw b
    exact hN w hw (by have ne : t w ≠ k := fun h => e ⟨w,hw,h⟩; omega)

theorem tailMin (t : Int → Nat) (N : Int) :
    ∃ r, N ≤ r ∧ ∀ z, N ≤ z → t r ≤ t z := by
  suffices ∀ k : Nat, (∃ z, N ≤ z ∧ t z = k) → ∃ r, N ≤ r ∧ ∀ z, N ≤ z → t r ≤ t z by
    exact this (t N) ⟨N,by omega,rfl⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨z,hz,a⟩
    by_cases h : ∃ y, N ≤ y ∧ t y < k
    · obtain ⟨y,hy,b⟩ := h
      exact ih _ b ⟨y,hy,rfl⟩
    exact ⟨z,hz,fun y hy => by have := show ¬t y < k from fun b => h ⟨y,hy,b⟩; omega⟩

/-- All small starting points precede all prospective second points. -/
structure Setup (t : Int → Nat) (p : Int → Int) (q N L : Int) : Prop where
  inj : RayInj t
  period : Period p q
  bands : Bands t p q N
  avoid : ¬Four t
  pos : 0 < q
  large : 4*q ≤ L
  threshold : 2*N ≤ L
  old : ∀ a b, 0 ≤ a → a < 2*q → L ≤ 2*b → t a < t b

variable {t : Int → Nat} {p : Int → Int} {q N L : Int}

theorem shifted (hp : Period p q) {x y : Int} (k : Int) (e : x = y + q*k) : p x = p y := by
  rw [e,Int.mul_comm q k,hp]

/-- If c has higher priority number than b's chosen class, a larger
point in class 2c-b must occur earlier than c. -/
theorem Setup.push (s : Setup t p q N L) (c u : Int) (hc : L ≤ c) (hu : p u < p c) :
    ∃ d k, c < d ∧ d = 2*c-u+q*k ∧ t d < t c := by
  have hq := s.pos
  have hL := s.large
  have hN := s.threshold
  let v := (c+1)/2
  let b := v+(u-v)%q
  let k := (u-v)/q
  have E : b = u-q*k := by
    unfold b k
    have := Int.emod_add_mul_ediv (u-v) q
    omega
  have bb : 0 ≤ 2*b-c ∧ 2*b-c < 2*q := by
    unfold b v
    have := Int.emod_nonneg (u-(c+1)/2) (by omega : q ≠ 0)
    have := Int.emod_lt_of_pos (u-(c+1)/2) hq
    omega
  have pb := shifted s.period (x := u) (y := b) k (by omega)
  have bc := s.bands b c (by omega) (by omega) (by omega) (.inl bb)
  have ab := s.old (2*b-c) b (by omega) (by omega) (by omega)
  refine ⟨2*c-b,k,by omega,by omega,?_⟩
  have ne : t c ≠ t (2*c-b) := fun e => by
    have := s.inj _ _ (by omega) (by omega) e
    omega
  apply Nat.lt_of_not_ge
  intro ge
  exact s.avoid ⟨2*b-c,b,c,2*c-b,by omega,by omega,by omega,by omega,ab,bc,by omega⟩

/-- At a point of earliest tail rank, doubling about it cannot increase
the numerical priority. -/
theorem Setup.double (s : Setup t p q N L) (r : Int) (hr : L ≤ r)
    (minr : ∀ z, L ≤ z → t r ≤ t z) (u : Int) : p (2*u-r) ≤ p u := by
  have hq := s.pos
  have hL := s.large
  have hN := s.threshold
  let a := (2*r-u)%q
  let k := (2*r-u)/q
  let c := 2*r-a
  have aa : 0 ≤ a ∧ a < q :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hq⟩
  have ec : c = u + q*k := by
    unfold c a k
    have := Int.emod_add_mul_ediv (2*r-u) q
    omega
  have pc := shifted s.period k ec
  have pd := shifted s.period (x := 2*c-r) (y := 2*u-r) (2*k)
    (by rw [Int.mul_left_comm q 2]; omega)
  have ab := s.old a r (by omega) (by omega) (by omega)
  have cc : c = 2*r-a := rfl
  have ne : t r ≠ t c := fun e => by
    have := s.inj _ _ (by omega) (by omega) e
    omega
  have bc : t r < t c := by have := minr c (by omega); omega
  apply Int.le_of_not_gt
  intro bad
  have cd := s.bands c (2*c-r) (by omega) (by omega) (by omega) (.inr (by omega))
  exact s.avoid ⟨a,r,c,2*c-r,by omega,by omega,by omega,by omega,ab,bc,cd⟩

/-- A class with larger priority number than r yields a class with the same
defect in which every tail rank is at least one greater. -/
theorem Setup.lift (s : Setup t p q N L) (odd : q%2=1)
    (r : Int) (hr : L ≤ r) (minr : ∀ z, L ≤ z → t r ≤ t z)
    (m : Nat) (u : Int) (bad : p r < p u)
    (bound : ∀ z k, L ≤ z → z = u+q*k → m ≤ t z) :
    ∃ v, p r < p v ∧ ∀ z k, L ≤ z → z = v+q*k → m+1 ≤ t z := by
  let j := (u+r)%2
  let v := (u+r+q*j)/2
  have ev : 2*v-r = u+q*j := by
    unfold v
    rcases show j=0 ∨ j=1 by unfold j; omega with e|e
    · rw [e,Int.mul_zero]; unfold j at e; omega
    · rw [e,Int.mul_one]; unfold j at e; omega
  have pv := shifted s.period j ev
  have gv := s.double r hr minr v
  refine ⟨v,by omega,?_⟩
  intro z k hz ez
  have pz := shifted s.period k ez
  obtain ⟨d,i,hd,ed,td⟩ := s.push z r hz (by omega)
  have de : d = u+q*(j+(2*k+i)) := by
    rw [Int.mul_add,Int.mul_add,Int.mul_left_comm q 2]
    omega
  have := bound d _ (by omega) de
  omega

theorem Setup.constant (s : Setup t p q N L) (odd : q%2=1) (x y : Int) : p x = p y := by
  obtain ⟨r,hr,minr⟩ := tailMin t L
  have all : ∀ w, p r = p w := by
    intro w
    have le : p r ≤ p w := by
      apply Int.le_of_not_gt
      intro h
      obtain ⟨d,_,hd,_,td⟩ := s.push r w hr h
      have := minr d (by omega)
      omega
    apply Int.le_antisymm le
    apply Int.le_of_not_gt
    intro bad
    have high : ∀ m : Nat, ∃ u, p r < p u ∧
        ∀ z k, L ≤ z → z = u+q*k → m ≤ t z := by
      intro m
      induction m with
      | zero => exact ⟨w,bad,fun _ _ _ _ => Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨u,b,qb⟩ := ih
        exact s.lift odd r hr minr n u b qb
    obtain ⟨K,upper⟩ := interval_bound t L q.toNat
    obtain ⟨u,_,h⟩ := high K
    let z := L+(u-L)%q
    have hq := s.pos
    have hz : L ≤ z ∧ z < L+q := by
      unfold z
      have := Int.emod_nonneg (u-L) (by omega : q ≠ 0)
      have := Int.emod_lt_of_pos (u-L) hq
      omega
    have ez : z = u+q*(-((u-L)/q)) := by
      rw [Int.mul_neg]
      unfold z
      have := Int.emod_add_mul_ediv (u-L) q
      omega
    have := upper z (by omega) (by omega)
    have := h z _ hz.1 ez
    omega
  exact (all x).symm.trans (all y)

theorem prepare (inj : RayInj t) (period : Period p q) (pos : 0 < q)
    (bands : Bands t p q N) (avoid : ¬Four t) : ∃ L, Setup t p q N L := by
  obtain ⟨K,upper⟩ := interval_bound t 0 (2*q).toNat
  obtain ⟨M,hM⟩ := rank_bound inj K
  let L := max (4*q) (max (2*N) (2*M))
  have hL : 4*q ≤ L ∧ 2*N ≤ L ∧ 2*M ≤ L := by unfold L; omega
  have s : Setup t p q N L := by
    refine ⟨inj,period,bands,avoid,pos,by omega,by omega,?_⟩
    intro a b ha hq hb
    have := upper a ha (by omega)
    by_cases low : t b < K
    · have := hM b (by omega) low
      omega
    omega
  exact ⟨L,s⟩

/-- Every eventual nonconstant odd-period priority on the two bands
forces an increasing progression. -/
theorem odd_period (inj : RayInj t) (period : Period p q) (pos : 0 < q)
    (odd : q%2=1) (bands : Bands t p q N) (avoid : ¬Four t)
    (x y : Int) : p x = p y := by
  obtain ⟨_,s⟩ := prepare inj period pos bands avoid
  exact s.constant odd x y

#print axioms odd_period

/-- A common finite modulus coprime to three will let us prescribe both
endpoints of a progression. -/
def CoprimePeriod (p : Int → Int) : Prop := ∃ m : Int, m%3=1 ∧ Period p m

def Goal (p : Int → Int) : Prop :=
  ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧ ∀ i j : Int, i%2=e → j%2≠e → p i ≤ p j

def NoPeaks (p : Int → Int) : Prop :=
  ∀ b c, p (2*b-c) < p b → p (2*c-b) < p c → False

theorem Setup.hop (s : Setup t p q N L) (b c : Int) (rise : p (2*b-c)<p b)
    (x k : Int) (hx : L ≤ x) (ex : x=b+q*k) :
    ∃ y j, x < y ∧ y = c+q*j ∧ t y < t x := by
  have := shifted s.period k ex
  obtain ⟨y,i,hy,ey,ty⟩ := s.push x (2*b-c) hx (by omega)
  exact ⟨y,2*k+i,hy,by rw [Int.mul_add,Int.mul_left_comm q 2]; omega,ty⟩

theorem Setup.noPeaks (s : Setup t p q N L) : NoPeaks p := by
  intro b c up down
  have impossible : ∀ n : Nat, ∀ x k, L ≤ x → x=b+q*k → t x = n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x k hx ex tx
      obtain ⟨y,j,hy,ey,ty⟩ := s.hop b c up x k hx ex
      obtain ⟨z,i,hz,ez,tz⟩ := s.hop c b down y j (by omega) ey
      exact ih (t z) (by omega) z i (by omega) ez rfl
  have hq := s.pos
  have := Int.emod_nonneg (b-L) (by omega : q ≠ 0)
  have := Int.emod_add_mul_ediv (b-L) q
  exact impossible _ (L+(b-L)%q) (-((b-L)/q)) (by omega) (by rw [Int.mul_neg]; omega) rfl

theorem CoprimePeriod.third (per : CoprimePeriod p) (a b : Int) :
    ∃ z, p (3*z+a) = p b ∧ (3*z+a)%4=b%4 := by
  obtain ⟨m,hm,h⟩ := per
  let k := (a-b)%3
  have qk : ((4*k)*m)%3 = k := by
    rw [Int.mul_emod _ m,hm,Int.mul_one,Int.emod_emod]
    unfold k; omega
  let z := (b+(4*k)*m-a)/3
  have ez : 3*z+a = b+(4*k)*m := by unfold z; unfold k at *; omega
  refine ⟨z,by rw [ez,h],?_⟩
  rw [ez,Int.mul_assoc]
  omega

theorem CoprimePeriod.combine
    (a : CoprimePeriod (fun z => p (2*z+0)))
    (b : CoprimePeriod (fun z => p (2*z+1))) : CoprimePeriod p := by
  obtain ⟨i,hi,u⟩ := a
  obtain ⟨j,hj,v⟩ := b
  refine ⟨4*(i*j),?_,?_⟩
  · rw [Int.mul_emod 4,Int.mul_emod i,hi,hj]; decide
  intro x k
  have e : k*(4*(i*j)) = 2*((2*k*j)*i) := by
    rw [Int.mul_comm i j, ← Int.mul_assoc k, Int.mul_comm k 4, ← Int.mul_assoc,
        ← Int.mul_assoc]
    rw [show (4:Int) = 2*2 by decide,Int.mul_assoc 2 2,Int.mul_assoc 2 (2*k),Int.mul_assoc 2 (2*k*j)]
  by_cases hx : x%2=0
  · have g := u (x/2) (2*k*j)
    dsimp only at g
    rw [Int.mul_add] at g
    rw [e,show x+2*(2*k*j*i)=2*(x/2)+2*(2*k*j*i)+0 by omega,g]
    congr 1; omega
  · have g := v (x/2) (2*k*i)
    dsimp only at g
    rw [Int.mul_add] at g
    have ee : 2*k*j*i=2*k*i*j := by rw [Int.mul_assoc,Int.mul_comm j i,← Int.mul_assoc]
    rw [e,ee,show x+2*(2*k*i*j)=2*(x/2)+2*(2*k*i*j)+1 by omega,g]
    congr 1; omega

/-- A separated parity consists of a low and high class modulo four. -/
def Group (p : Int → Int) (r e : Int) : Prop :=
  0 ≤ e ∧ e ≤ 1 ∧
    ∀ i j : Int, i%2=r → i/2%2=e → j%2=r → j/2%2≠e → p i ≤ p j

theorem getGroup {r : Int} (_hr : 0 ≤ r ∧ r ≤ 1) (g : Goal (fun z => p (2*z+r))) :
    ∃ e, Group p r e := by
  obtain ⟨e,a,b,h⟩ := g
  refine ⟨e,a,b,?_⟩
  intro i j hi ei hj ej
  have := h (i/2) (j/2) ei ej
  dsimp only at this
  rwa [show 2*(i/2)+r=i by omega,show 2*(j/2)+r=j by omega] at this

theorem groupWitness {r s e f : Int} (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (u : Group p r e) (v : Group p s f)
    (bad : ¬∀ i j : Int, i%2=r → j%2=s → p i ≤ p j) :
    ∃ i j : Int, i%2=r ∧ i/2%2≠e ∧ j%2=s ∧ j/2%2=f ∧ p j < p i := by
  have ee := u.1; have ek := u.2.1; have ff := v.1; have fk := v.2.1
  apply Classical.byContradiction
  intro miss
  apply bad
  intro i j hi hj
  have a : ∃ x : Int, x%2=r ∧ x/2%2≠e ∧ p i ≤ p x := by
    by_cases h : i/2%2=e
    · exact ⟨2*(1-e)+r,by omega,by omega,u.2.2 _ _ hi h (by omega) (by omega)⟩
    exact ⟨i,hi,h,by omega⟩
  have b : ∃ y : Int, y%2=s ∧ y/2%2=f ∧ p y ≤ p j := by
    by_cases h : j/2%2=f
    · exact ⟨j,hj,h,by omega⟩
    exact ⟨2*f+s,by omega,by omega,v.2.2 _ _ (by omega) (by omega) hj h⟩
  obtain ⟨x,hx,kx,px⟩ := a
  obtain ⟨y,hy,ky,py⟩ := b
  exact Int.le_of_not_gt (fun h => miss ⟨x,y,hx,kx,hy,ky,by omega⟩)

theorem combineGoal (a : Goal (fun z => p (2*z+0))) (b : Goal (fun z => p (2*z+1)))
    (per : CoprimePeriod p) (safe : NoPeaks p) : Goal p := by
  obtain ⟨e,E⟩ := getGroup (by omega) a
  obtain ⟨o,O⟩ := getGroup (by omega) b
  have ee := E.1; have ek := E.2.1; have oo := O.1; have ok := O.2.1
  apply Classical.byContradiction
  intro fail
  have fb : ¬∀ i j : Int, i%2=0 → j%2=1 → p i ≤ p j := fun h =>
    fail ⟨0,by omega,by omega,fun i j hi hj => h _ _ hi (by omega)⟩
  have fc : ¬∀ i j : Int, i%2=1 → j%2=0 → p i ≤ p j := fun h =>
    fail ⟨1,by omega,by omega,fun i j hi hj => h _ _ hi (by omega)⟩
  obtain ⟨x,y,ex,hx,ey,hy,up⟩ := groupWitness (by omega) (by omega) E O fb
  obtain ⟨z,w,ez,hz,ew,hw,dn⟩ := groupWitness (by omega) (by omega) O E fc
  have s : p (3*x-2*y) ≥ p (2*x-y) := by
    apply Int.le_of_not_gt
    intro bad
    exact safe x (2*x-y) (by rwa [show 2*x-(2*x-y)=y by omega])
      (by rwa [show 2*(2*x-y)-x=3*x-2*y by omega])
  have t : p (3*z-2*w) ≥ p (2*z-w) := by
    apply Int.le_of_not_gt
    intro bad
    exact safe z (2*z-w) (by rwa [show 2*z-(2*z-w)=w by omega])
      (by rwa [show 2*(2*z-w)-z=3*z-2*w by omega])
  let m := p (2*x-y)
  have lowE : ∀ i : Int, i%2=0 → i/2%2=e → p i ≤ m := by
    intro i ri si
    have l := E.2.2 i (2*z-w) ri si (by omega) (by omega)
    have g := O.2.2 (3*z-2*w) (2*x-y) (by omega) (by omega) (by omega) (by omega)
    unfold m; omega
  have highE : ∀ i : Int, i%2=0 → i/2%2≠e → m ≤ p i := by
    intro i ri si
    have g := E.2.2 (3*x-2*y) i (by omega) (by omega) ri si
    unfold m; omega
  have lowO : ∀ i : Int, i%2=1 → i/2%2=o → p i ≤ m := by
    intro i ri si
    exact O.2.2 i (2*x-y) ri si (by omega) (by omega)
  have highO : ∀ i : Int, i%2=1 → i/2%2≠o → m ≤ p i := by
    intro i ri si
    have l := E.2.2 (3*x-2*y) (2*z-w) (by omega) (by omega) (by omega) (by omega)
    have g := O.2.2 (3*z-2*w) i (by omega) (by omega) ri si
    unfold m; omega
  have noHigh : ∀ i j : Int, i%2=0 → j%2=1 → m < p i → m < p j → False := by
    intro i j ri rj pi pj
    have si : i/2%2≠e := fun he => by have := lowE i ri he; omega
    have sj : j/2%2≠o := fun ho => by have := lowO j rj ho; omega
    exact safe i j (by have := lowO (2*i-j) (by omega) (by omega); omega)
      (by have := lowE (2*j-i) (by omega) (by omega); omega)
  have noLow : ∀ i j : Int, i%2=0 → j%2=1 → p i < m → p j < m → False := by
    intro i j ri rj pi pj
    have si : i/2%2=e := by by_cases he : i/2%2=e; exact he; have := highE i ri he; omega
    have sj : j/2%2=o := by by_cases ho : j/2%2=o; exact ho; have := highO j rj ho; omega
    obtain ⟨u,pu,eu⟩ := per.third (-(2*j)) i
    have qu : 3*u+ -(2*j) = 3*u-2*j := by omega
    rw [qu] at pu eu
    have qu' := highE u (by omega) (by omega)
    have qv := highO (2*u-j) (by omega) (by omega)
    exact safe u (2*u-j) (by rw [show 2*u-(2*u-j)=j by omega]; omega)
      (by rw [show 2*(2*u-j)-u=3*u-2*j by omega,pu]; omega)
  by_cases h : m < p x
  · have pm : p w < m := by
      have := Int.le_of_not_gt (noHigh x z ex ez h)
      omega
    let j := (x+w)/2
    have bj : 2*j-x=w := by unfold j; omega
    have ej : j%2=1 := by unfold j; omega
    have hi := Int.le_of_not_gt (noHigh x (2*x-j) ex (by omega) h)
    have lo := Int.le_of_not_gt (noLow w j ew ej pm)
    exact safe x j (by omega) (by rw [bj]; omega)
  · have pm : p y < m := by omega
    have hn : m < p z := by
      have := Int.le_of_not_gt (fun hw' => noLow w y ew ey hw' pm)
      omega
    let j := (z+y)/2
    have bj : 2*j-z=y := by unfold j; omega
    have ej : j%2=0 := by unfold j; omega
    have hi := Int.le_of_not_gt (fun u => noHigh (2*z-j) z (by omega) ez u hn)
    have lo := Int.le_of_not_gt (fun u => noLow j y ej ey u pm)
    exact safe z j (by omega) (by rw [bj]; omega)

/-- A finite binary tree with constant leaves and weak separation at each
internal node. The two subtrees need not have the same height. -/
inductive Binary : (Int → Int) → Prop
  | const {p : Int → Int} (h : ∀ x y, p x = p y) : Binary p
  | node {p : Int → Int} (h : Goal p)
      (a : Binary (fun z => p (2*z+0))) (b : Binary (fun z => p (2*z+1))) : Binary p

theorem Binary.goal (h : Binary p) : Goal p := by
  cases h with
  | const eq => exact ⟨0,by omega,by omega,fun i j _ _ => Int.le_of_eq (eq i j)⟩
  | node h _ _ => exact h

/-- The exact band widths pass to both parity restrictions. -/
theorem Setup.child (s : Setup t p q N L) (even : q%2=0) (r : Int) (hr : 0 ≤ r ∧ r ≤ 1) :
    ∃ L', Setup (fun z => t (2*z+r)) (fun z => p (2*z+r)) (q/2) (max N 0) L' := by
  have hq := s.pos
  apply prepare
  · intro x y hx hy e
    have := s.inj (2*x+r) (2*y+r) (by omega) (by omega) e
    omega
  · intro x k
    dsimp only
    have a : 2*(k*(q/2)) = k*q := by rw [Int.mul_left_comm,show 2*(q/2)=q by omega]
    rw [show 2*(x+k*(q/2))+r=2*x+r+k*q by omega,s.period]
  · omega
  · intro x y hx hy a b
    apply s.bands _ _ (by omega) (by omega) a
    omega
  · rintro ⟨a,b,c,d,ha,hb,ac,bd,ab,bc,cd⟩
    exact s.avoid ⟨2*a+r,2*b+r,2*c+r,2*d+r,by omega,by omega,by omega,by omega,ab,bc,cd⟩

theorem Setup.classify (s : Setup t p q N L) : Binary p ∧ CoprimePeriod p := by
  suffices ∀ k : Nat, ∀ {t p q N L}, Setup t p q N L → q ≤ (k : Int) →
      Binary p ∧ CoprimePeriod p from
    this q.toNat s (by omega)
  intro k
  induction k with
  | zero =>
    intro t p q N L s h
    have := s.pos; omega
  | succ k ih =>
    intro t p q N L s h
    have := s.pos
    by_cases e : q%2=0
    · obtain ⟨_,a⟩ := s.child e 0 (by omega)
      obtain ⟨_,b⟩ := s.child e 1 (by omega)
      obtain ⟨ta,pa⟩ := ih a (by omega)
      obtain ⟨tb,pb⟩ := ih b (by omega)
      have per := CoprimePeriod.combine pa pb
      exact ⟨.node (combineGoal ta.goal tb.goal per s.noPeaks) ta tb,per⟩
    have c := s.constant (by omega)
    exact ⟨.const c,1,by decide,fun x j => c _ _⟩

/-- On a ray avoiding increasing four-term progressions, every periodic
priority even on just the two narrow bands is binary with ties allowed. -/
theorem binary_necessary (inj : RayInj t) (period : Period p q) (pos : 0 < q)
    (bands : Bands t p q N) (avoid : ¬Four t) : Binary p := by
  obtain ⟨_,s⟩ := prepare inj period pos bands avoid
  exact s.classify.1

#print axioms binary_necessary
end Erdos195.OddPriority
