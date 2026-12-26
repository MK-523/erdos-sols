import Std

/-!
The middle window may have an arbitrary order. In the other two windows
only a single residue each needs to lead. A hole, or a point whose
comparisons need to be changed, can be removed from the good set D.
-/

namespace Erdos195.MiddlePacking

def A (n x : Int) : Prop := 0 ≤ x ∧ x < n
def B (n x : Int) : Prop := -2*n ≤ x ∧ x < 0
def C (n x : Int) : Prop := n ≤ x ∧ x < 4*n

def Before (t : Int → Nat) (D u w : Int → Prop) : Prop :=
  ∀ x y, D x → D y → u x → w y → t x < t y

def Leads (t : Int → Nat) (D u : Int → Prop) (m r : Int) : Prop :=
  ∀ x y, D x → D y → u x → u y → x%m=r → y%m ≠ r → t x < t y

structure Layout (t : Int → Nat) (D : Int → Prop) (n m r s : Int) : Prop where
  inj : ∀ x y, t x = t y → x = y
  ab : Before t D (A n) (B n)
  bc : Before t D (B n) (C n)
  ac : Before t D (A n) (C n)
  first : Leads t D (A n) m r
  last : Leads t D (C n) m s

/-- All four entries are in the same residue v modulo h. -/
def Hit (t : Int → Nat) (D : Int → Prop) (h v : Int) : Prop :=
  ∃ a b c d : Int, a ≠ b ∧ a+c=2*b ∧ b+d=2*c ∧
    t a < t b ∧ t b < t c ∧ t c < t d ∧
    D a ∧ D b ∧ D c ∧ D d ∧ a%h=v ∧ b%h=v ∧ c%h=v ∧ d%h=v

def Loss (D : Int → Prop) (n h v : Int) : Prop :=
  ∃ x : Int, -2*n ≤ x ∧ x < 4*n ∧ x%h=v ∧ ¬D x

/-- Multiples of h stay in one fiber. -/
theorem fiber {v h : Int} (hv : 0 ≤ v) (lt : v < h) (j : Int) :
    (v+j*h)%h=v := by
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hv lt]

theorem different {x y m : Int} (h : (x-y)%m ≠ 0) : x%m ≠ y%m :=
  fun e => h (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)

theorem offset {x y a m : Int} (u : x%m=(a-y)%m) :
    (x+y)%m=a%m := by
  rw [Int.add_emod, u, Int.emod_add_emod, Int.add_comm, Int.emod_add_emod]
  congr 1
  omega

/-- When the two favored classes differ by twice the chosen step,
the slots 2,3,4,5 supply the progression directly. -/
theorem direct {t : Int → Nat} {D : Int → Prop} {n m r s h v : Int}
    (layout : Layout t D n m r s) (hn : 0 < n)
    (vh : 0 ≤ v) (lt : v < h) (low : v+3*h < n) (high : n ≤ v+4*h)
    (size : 6*h ≤ 2*n) (eh : h%m ≠ 0) (delta : (2*h)%m=(s-r)%m)
    (vr : (v+2*h)%m=r) (hs : s%m=s) :
    Hit t D h v ∨ Loss D n h v := by
  by_cases miss : Loss D n h v
  · exact Or.inr miss
  left
  have good (j : Int) (hj : -2*n ≤ v+j*h ∧ v+j*h < 4*n) : D (v+j*h) := by
    exact Classical.byContradiction fun bad => miss ⟨_,hj.1,hj.2,fiber vh lt j,bad⟩
  have d2 := good 2 (by omega)
  have d3 := good 3 (by omega)
  have d4 := good 4 (by omega)
  have d5 := good 5 (by omega)
  have a2 : A n (v+2*h) := by unfold A; omega
  have a3 : A n (v+3*h) := by unfold A; omega
  have c4 : C n (v+4*h) := by unfold C; omega
  have c5 : C n (v+5*h) := by unfold C; omega
  have vs : (v+4*h)%m=s := by
    rw [show v+4*h = v+2*h+(2*h) by omega,Int.add_emod, vr, delta, Int.add_comm,
      Int.emod_add_emod, show s-r+r=s by omega,hs]
  have nr : (v+3*h)%m ≠ r := by
    rw [← vr]
    exact different (by rw [show v+3*h-(v+2*h)=h by omega]; exact eh)
  have ns : (v+5*h)%m ≠ s := by
    rw [← vs]
    exact different (by rw [show v+5*h-(v+4*h)=h by omega]; exact eh)
  exact ⟨v+2*h,v+3*h,v+4*h,v+5*h,by omega,by omega,by omega,
    layout.first _ _ d2 d3 a2 a3 vr nr,layout.ac _ _ d3 d4 a3 c4,
    layout.last _ _ d4 d5 c4 c5 vs ns,d2,d3,d4,d5,
    fiber vh lt 2,fiber vh lt 3,fiber vh lt 4,fiber vh lt 5⟩

theorem backward {t : Int → Nat} {D : Int → Prop} {v h a b c d : Int}
    (inj : ∀ x y, t x = t y → x = y) (no : ¬Hit t D h v)
    (da : D a) (db : D b) (dc : D c) (dd : D d)
    (ha : a%h=v) (hb : b%h=v) (hc : c%h=v) (hd : d%h=v)
    (ne : a ≠ b) (x : a+c=2*b) (y : b+d=2*c) (u : t a < t b) (w : t b < t c) :
    t d < t c := by
  rcases Nat.lt_trichotomy (t c) (t d) with e|e|e
  · exact False.elim (no ⟨a,b,c,d,ne,x,y,u,w,e,da,db,dc,dd,ha,hb,hc,hd⟩)
  · have := inj _ _ e
    omega
  · exact e

/-- Slots (3,1,-1,-3), (3,0,-3,-6), and (-6,-1,4,9).
The first two rows force the first comparison in the third row. -/
theorem chain {t : Int → Nat} {D : Int → Prop} {n m r s h v : Int}
    (layout : Layout t D n m r s) (hn : 0 < n)
    (vh : 0 ≤ v) (lt : v < h) (low : v+3*h < n) (high : n ≤ v+4*h)
    (size : 6*h ≤ 2*n) (hm : 4 ∣ m) (eh : h%2=1) (delta : h%m=(s-r)%m)
    (vr : (v+3*h)%m=r) (hs : s%m=s) :
    Hit t D h v ∨ Loss D n h v := by
  by_cases miss : Loss D n h v
  · exact Or.inr miss
  left
  apply Classical.byContradiction
  intro no
  have good (j : Int) (hj : -2*n ≤ v+j*h ∧ v+j*h < 4*n) : D (v+j*h) := by
    exact Classical.byContradiction fun bad => miss ⟨_,hj.1,hj.2,fiber vh lt j,bad⟩
  have d0 := good 0 (by omega)
  have d1 := good 1 (by omega)
  have d3 := good 3 (by omega)
  have d4 := good 4 (by omega)
  have d9 := good 9 (by omega)
  have l1 := good (-1) (by omega)
  have l3 := good (-3) (by omega)
  have l6 := good (-6) (by omega)
  have a0 : A n (v+0*h) := by unfold A; omega
  have a1 : A n (v+1*h) := by unfold A; omega
  have a3 : A n (v+3*h) := by unfold A; omega
  have b1 : B n (v+(-1)*h) := by unfold B; omega
  have b3 : B n (v+(-3)*h) := by unfold B; omega
  have c4 : C n (v+4*h) := by unfold C; omega
  have c9 : C n (v+9*h) := by unfold C; omega
  have vs : (v+4*h)%m=s := by
    rw [show v+4*h = v+3*h+h by omega,Int.add_emod, vr, delta, Int.add_comm,
      Int.emod_add_emod, show s-r+r=s by omega,hs]
  have sep (x y : Int) (xy : x%4 ≠ y%4) : x%m ≠ y%m := by
    intro eq
    apply xy
    rw [← Int.emod_emod_of_dvd x hm, ← Int.emod_emod_of_dvd y hm,eq]
  have n1 : (v+1*h)%m ≠ r := by rw [←vr]; apply sep; omega
  have n0 : (v+0*h)%m ≠ r := by rw [←vr]; apply sep; omega
  have n9 : (v+9*h)%m ≠ s := by rw [←vs]; apply sep; omega
  have r31 := backward layout.inj no d3 d1 l1 l3 (fiber vh lt _) (fiber vh lt _)
    (fiber vh lt _) (fiber vh lt _) (by omega) (by omega) (by omega)
    (layout.first _ _ d3 d1 a3 a1 vr n1) (layout.ab _ _ d1 l1 a1 b1)
  have r63 := backward layout.inj no d3 d0 l3 l6 (fiber vh lt _) (fiber vh lt _)
    (fiber vh lt _) (fiber vh lt _) (by omega) (by omega) (by omega)
    (layout.first _ _ d3 d0 a3 a0 vr n0) (layout.ab _ _ d0 l3 a0 b3)
  exact no ⟨v+(-6)*h,v+(-1)*h,v+4*h,v+9*h,by omega,by omega,by omega,
    Nat.lt_trans r63 r31,layout.bc _ _ l1 d4 b1 c4,layout.last _ _ d4 d9 c4 c9 vs n9,
    l6,l1,d4,d9,fiber vh lt _,fiber vh lt _,fiber vh lt _,fiber vh lt _⟩

theorem step (n m d : Int) (hm : 0 < m) :
    ∃ h, n ≤ 4*h ∧ 4*h < n+4*m ∧ h%m=d%m := by
  let g := (n+3)/4
  have lo := Int.emod_nonneg (d-g) (by omega : m ≠ 0)
  have hi := Int.emod_lt_of_pos (d-g) hm
  refine ⟨(d-g)%m+g,?_,?_,?_⟩
  · unfold g at *
    omega
  · unfold g at *
    omega
  · rw [Int.emod_add_emod,show d-g+g=d by omega]

theorem select (n m r s : Int) (hm : 0 < m) (four : 4 ∣ m) :
    ∃ h k : Int, n ≤ 4*h ∧ 4*h < n+4*m ∧
    ((k=2 ∧ h%m ≠ 0 ∧ (2*h)%m=(s-r)%m) ∨ (k=3 ∧ h%2=1 ∧ h%m=(s-r)%m)) := by
  have two : 2 ∣ m := by omega
  by_cases odd : (s-r)%2=1
  · obtain ⟨h,low,high,hmod⟩ := step n m (s-r) hm
    refine ⟨h,3,low,high,Or.inr ⟨rfl,?_,hmod⟩⟩
    rw [← Int.emod_emod_of_dvd h two,hmod,Int.emod_emod_of_dvd _ two,odd]
  let z := (s-r)%m
  have ez : z%2 = (s-r)%2 := Int.emod_emod_of_dvd _ two
  have lo : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hi : z < m := Int.emod_lt_of_pos _ hm
  let e := if z=0 then m/2 else z/2
  have ep : 0 < e ∧ e < m := by unfold e; split <;> omega
  have twice : (2*e)%m=z := by
    unfold e
    split
    · rw [show 2*(m/2)=m by omega, Int.emod_self]; omega
    · rw [show 2*(z/2)=z by omega,Int.emod_eq_of_lt lo hi]
  obtain ⟨h,low,high,hmod⟩ := step n m e hm
  refine ⟨h,2,low,high,Or.inl ⟨rfl,?_,?_⟩⟩
  · rw [hmod,Int.emod_eq_of_lt (by omega) ep.2]
    omega
  · rw [Int.mul_emod 2 h,hmod,← Int.mul_emod]
    exact twice

/-- For each i from zero to count-1 there is a four-term progression
or an exceptional point in a different residue class modulo h. -/
theorem packing {t : Int → Nat} {D : Int → Prop} {n m r s count : Int}
    (layout : Layout t D n m r s) (hm : 0 < m) (four : 4 ∣ m)
    (hr : 0 ≤ r ∧ r < m) (hs : 0 ≤ s ∧ s < m)
    (size : 16*m ≤ n) (room : 4*(m*count)+12*m ≤ n) :
    ∃ h u : Int, n ≤ 4*h ∧ 4*h < n+4*m ∧ 0 ≤ u ∧ u < m ∧
      ∀ i, 0 ≤ i → i < count →
        (0 ≤ u+m*i ∧ u+m*i < h) ∧ (Hit t D h (u+m*i) ∨ Loss D n h (u+m*i)) := by
  obtain ⟨h,k,hl,hu,cases⟩ := select n m r s hm four
  let u := (r-k*h)%m
  have up : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have ul : u < m := Int.emod_lt_of_pos _ hm
  refine ⟨h,u,hl,hu,up,ul,?_⟩
  intro i hi hi'
  have pos := Int.mul_nonneg (Int.le_of_lt hm) hi
  have mul := Int.mul_le_mul_of_nonneg_left (by omega : i+1 ≤ count) (Int.le_of_lt hm)
  rw [Int.mul_add,Int.mul_one] at mul
  have vr : (u+m*i+k*h)%m=r := by
    have eq : (u+m*i)%m=(r-k*h)%m := by
      rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt up ul]
    rw [offset eq,Int.emod_eq_of_lt hr.1 hr.2]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  have sr := Int.emod_eq_of_lt hs.1 hs.2
  rcases cases with ⟨eq,eh,delta⟩|⟨eq,eh,delta⟩
  · subst k
    exact direct layout (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) eh delta vr sr
  · subst k
    exact chain layout (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) four eh delta vr sr

theorem disjoint {m h u i j x : Int} (hm : 0 < m) (lt : i < j)
    (hi : x%h=u+m*i) (hj : x%h=u+m*j) : False := by
  have := Int.mul_lt_mul_of_pos_left lt hm
  omega

#print axioms packing
#print axioms disjoint
end Erdos195.MiddlePacking
