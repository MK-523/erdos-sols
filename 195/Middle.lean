import Std

/-!
Three windows in an arithmetic progression of integers, written in affine
coordinates. No comparison rule is imposed in the middle window.
-/
namespace Erdos195.Middle

def Witness (t : Int → Nat) : Prop :=
  ∃ a b c d : Int, a ≠ b ∧ a+c = 2*b ∧ b+d = 2*c ∧
    t a < t b ∧ t b < t c ∧ t c < t d

def A (n i : Int) : Prop := 0 ≤ i ∧ i < n
def B (n i : Int) : Prop := -n-9 ≤ i ∧ i < 0
def C (n i : Int) : Prop := n ≤ i ∧ i ≤ 2*n+6

def Before (t : Int → Nat) (u v : Int → Prop) : Prop :=
  ∀ a b, u a → v b → t a < t b

def Prefers (t : Int → Nat) (u : Int → Prop) (p : Int) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ ∀ a b, u a → u b → a%2=p → b%2 ≠ p → t a < t b

def Child (t : Int → Nat) (u : Int → Prop) (p r : Int) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ∀ a b, u a → u b →
    a%4=p+2*r → b%4=p+2*(1-r) → t a < t b

/-- If the incoming pair occurs in order in A, the two points in B
must occur in reverse order or give a four-term progression. -/
theorem backward {t : Int → Nat} {n : Int}
    (ab : Before t (A n) (B n))
    (inj : ∀ a b, B n a → B n b → t a = t b → a = b)
    (no : ¬Witness t)
    {x z : Int} (hx : B n (-x)) (hz : B n (-z)) (lt : x < z)
    (hb : A n (z-2*x)) (h : t (2*z-3*x) < t (z-2*x)) :
    t (-z) < t (-x) := by
  rcases Nat.lt_trichotomy (t (-z)) (t (-x)) with k|k|k
  · exact k
  · have := inj _ _ hz hx k
    omega
  · exact False.elim (no ⟨2*z-3*x,z-2*x,-x,-z,by omega,by omega,by omega,
      h,ab _ _ hb hx,k⟩)

/-- The first window needs two parity comparisons, the third only one.
The middle window can be permuted arbitrarily. -/
theorem arbitrary_middle (t : Int → Nat) (n : Int) (hn : n ≥ 32)
    (ab : Before t (A n) (B n)) (bc : Before t (B n) (C n))
    (inj : ∀ a b, B n a → B n b → t a = t b → a = b)
    (ha : ∃ p r, Prefers t (A n) p ∧ Child t (A n) p r)
    (hc : ∃ q, Prefers t (C n) q) : Witness t := by
  obtain ⟨p,r,⟨p0,p1,a1⟩,⟨r0,r1,a2⟩⟩ := ha
  obtain ⟨q,q0,q1,c1⟩ := hc
  have ac : Before t (A n) (C n) := by
    intro a c hu hv
    have m : B n (-1) := by unfold B; omega
    exact Nat.lt_trans (ab _ _ hu m) (bc _ _ m hv)
  by_cases eq : p = q
  · let b := n-1-((n-1-(1-p))%2)
    have hb : n-2 ≤ b ∧ b ≤ n-1 ∧ b%2 ≠ p := by unfold b; omega
    have u : A n (b-3) := by unfold A; omega
    have v : A n b := by unfold A; omega
    have w : C n (b+3) := by unfold C; omega
    have s : C n (b+6) := by unfold C; omega
    exact ⟨b-3,b,b+3,b+6,by omega,by omega,by omega,
      a1 _ _ u v (by omega) hb.2.2, ac _ _ v w, c1 _ _ w s (by omega) (by omega)⟩
  apply Classical.byContradiction
  intro no
  let x := 4-(p+2*r)
  let m := n/2 + x
  let z := m-((m+p+2*(1-r))%4)
  let y := n+2*x+((1-p-n)%2)
  have h1 : 1 ≤ x ∧ x ≤ 4 ∧ (-x)%4=p+2*r ∧ (-x)%2=p := by
    unfold x; omega
  have h2 : n/2+x-3 ≤ z ∧ z ≤ n/2+x ∧ (-z)%4=p+2*(1-r) ∧ (-z)%2=p := by
    unfold z m; omega
  have h3 : n+2*x ≤ y ∧ y ≤ n+2*x+1 ∧ (-y)%2 ≠ p := by
    unfold y; omega
  have bx : B n (-x) := by unfold B; omega
  have bz : B n (-z) := by unfold B; omega
  have by' : B n (-y) := by unfold B; omega
  have zx : t (-z) < t (-x) := by
    have u : A n (2*z-3*x) := by unfold A; omega
    have v : A n (z-2*x) := by unfold A; omega
    exact backward ab inj no bx bz (by omega) v (a2 _ _ u v (by omega) (by omega))
  have yz : t (-y) < t (-z) := by
    have u : A n (2*y-3*z) := by unfold A; omega
    have v : A n (y-2*z) := by unfold A; omega
    exact backward ab inj no bz by' (by omega) v (a1 _ _ u v (by omega) (by omega))
  have w : C n (y-2*x) := by unfold C; omega
  have s : C n (2*y-3*x) := by unfold C; omega
  exact no ⟨-y,-x,y-2*x,2*y-3*x,by omega,by omega,by omega,
    Nat.lt_trans yz zx,bc _ _ bx w,c1 _ _ w s (by omega) (by omega)⟩

#print axioms arbitrary_middle
end Erdos195.Middle
