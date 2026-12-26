import BandKey

/-! An explicit nonbinary order for arbitrary three finite windows. -/
namespace Erdos195.Windows
open BandKey
set_option maxHeartbeats 4000000

def layer (n : Int) (x : Int) : Nat :=
  if x < 0 then 1 else if x < n then 0 else if x < 2*n then 3 else 2

def width (R : Nat) (n : Int) (x : Int) := 2*R + layer n x

/-- Outside the finite box equal keys are allowed. -/
def t (R : Nat) (n : Int) := rank (width R n)

theorem inject {x y n : Int} {R : Nat} (a : x.natAbs ≤ R) (b : y.natAbs ≤ R)
    (eq : t R n x = t R n y) : x=y := by
  have e : width R n x = width R n y := by
    rcases Nat.lt_trichotomy (width R n x) (width R n y) with u|u|u
    · exact False.elim (Nat.ne_of_lt (bands _ _ _ u) eq)
    · exact u
    · exact False.elim (Nat.ne_of_lt (bands _ _ _ u) eq.symm)
  apply Classical.byContradiction
  intro ne
  unfold t rank at eq
  rw [e] at eq
  have := separated (width R n y%2) (width R n y) (by omega) x y ne (Nat.add_left_cancel eq)
  unfold width at this
  omega

theorem earlier {R : Nat} {n x y : Int} (h : layer n x < layer n y) :
    t R n x < t R n y :=
  bands (width R n) x y (by unfold width; omega)

theorem description (R : Nat) (n a b c d : Int)
    (a₀ : 0 ≤ a) (an : a<n) (hb : b<0) (hc : 2*n ≤ c)
    (hd : n ≤ d) (hd' : d<2*n) :
    t R n a < t R n b ∧ t R n b < t R n c ∧ t R n c < t R n d := by
  refine ⟨earlier ?_,earlier ?_,earlier ?_⟩ <;>
    simp [layer,hb,an,show ¬a<0 by omega,show ¬c<0 by omega,
      show ¬c<n by omega,show ¬c<2*n by omega,show ¬d<0 by omega,
      show ¬d<n by omega,hd']

theorem place {n : Int} (hn : 0 < n) (x : Int) (R : Nat) :
    (0 ≤ x ∧ x<n ∧ width R n x = 2*R) ∨
    (x<0 ∧ width R n x = 2*R+1) ∨
    (2*n ≤ x ∧ width R n x = 2*R+2) ∨
    (n ≤ x ∧ x<2*n ∧ width R n x = 2*R+3) := by
  unfold width layer
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- The strict comparisons cannot all hold, regardless of the sign of the step. -/
theorem noFour (R : Nat) {n : Int} (hn : 0<n) (a b c d : Int)
    (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : t R n a < t R n b) (bc : t R n b < t R n c) (cd : t R n c < t R n d) :
    False := by
  let w := width R n
  have e := mono w a b ab
  have f := mono w b c bc
  have g := mono w c d cd
  have u : ¬(w a=w b ∧ w b=w c) := fun p => triple w a b c ac ab bc p.1 p.2
  have v : ¬(w b=w c ∧ w c=w d) := fun p => triple w b c d bd bc cd p.1 p.2
  have pa := place hn a R
  have pb := place hn b R
  have pc := place hn c R
  have pd := place hn d R
  have forced : w a=w b ∧ w c=w d ∧ w b%2 ≠ w c%2 := by
    unfold w at e f g u v ⊢
    omega
  exact obstruct w a b c d ac bd ab bc cd forced.1 forced.2.1 (.inr forced.2.2)

/-- In a full negative interval with just one parity split, any continuation
through twice its radius necessarily creates a decreasing progression. -/
theorem extension {s : Int → Nat} {m p : Int} (size : 12 ≤ m) (bit : 0 ≤ p ∧ p ≤ 1)
    (first : ∀ a b, 0 ≤ a → a ≤ 1 → -m ≤ b → b < 0 → s a < s b)
    (next : ∀ c d, -m ≤ c → c < 0 → -2*m ≤ d → d < -m → s c < s d)
    (splitB : ∀ b c, -m ≤ b → b < 0 → -m ≤ c → c < 0 →
      b%2=p → c%2≠p → s b < s c) :
    ∃ a h : Int, 0<h ∧ h%2=1 ∧ s a < s (a-h) ∧ s (a-h) < s (a-2*h) ∧
      s (a-2*h) < s (a-3*h) := by
  let a := 1-p
  let h := (m+a)/2 - (((m+a)/2-1)%2)
  have good : 0<h ∧ h%2=1 ∧ -m ≤ a-h ∧ a-h<0 ∧ -m ≤ a-2*h ∧ a-2*h<0 ∧
      -2*m ≤ a-3*h ∧ a-3*h < -m := by unfold h a; omega
  unfold a at good
  exact ⟨1-p,h,good.1,good.2.1,first (1-p) (1-p-h) (by omega) (by omega) (by omega) (by omega),
    splitB _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    next _ _ (by omega) (by omega) (by omega) (by omega)⟩

#print axioms extension
#print axioms inject
#print axioms description
#print axioms noFour
end Erdos195.Windows
