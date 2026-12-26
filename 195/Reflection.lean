import Std

/-!
A restriction on the centers of ordered triples, with no assumptions on blocks.
For every sufficiently large b of one parity, either b or a single earlier
point in a specified class of the other parity is the center of many ordered
triples. Their distinct absolute steps lie in a short interval.
-/
namespace Erdos195.Reflection

def Triple (t : Int → Nat) (c h : Int) : Prop :=
  t (c-h) < t c ∧ t c < t (c+h)

/-- Only finitely many points have rank below a given threshold. -/
private theorem bounded {t : Int → Nat} (inj : Function.Injective t) (n : Nat) :
    ∃ m : Nat, ∀ x, t x < n → x.natAbs < m := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases e : ∃ x, t x = n
    · obtain ⟨x,hx⟩ := e
      refine ⟨m+x.natAbs+1,fun y hy => ?_⟩
      by_cases h : t y < n
      · have := hm y h
        omega
      have := inj (show t y = t x by omega)
      omega
    · exact ⟨m,fun y hy => hm y (by have ne : t y ≠ n := fun u => e ⟨y,u⟩; omega)⟩

private theorem farthest {p : Int → Prop} (m : Nat)
    (bound : ∀ x, p x → x.natAbs < m) (ex : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → y.natAbs ≤ x.natAbs := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := ex
    have := bound x hx
    omega
  | succ m ih =>
    by_cases h : ∃ x, p x ∧ x.natAbs = m
    · obtain ⟨x,hx,e⟩ := h
      exact ⟨x,hx,fun y hy => by have := bound y hy; omega⟩
    · exact ih (fun y hy => by
        have := bound y hy
        have ne : y.natAbs ≠ m := fun e => h ⟨y,hy,e⟩
        omega)

def seed (s : Int) (i : Nat) : Int := (s+2)%4 - 4 - 4*i

/-- Every sufficiently distant point follows all of the chosen seeds. -/
private theorem late {t : Int → Nat} (inj : Function.Injective t)
    (s : Int) (n : Nat) : ∃ B : Nat, ∀ b : Int, B ≤ b.natAbs →
    ∀ i, i < n → t (seed s i) < t b := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := bounded inj (t (seed s n)+1)
    refine ⟨B+C,fun b hb i hi => ?_⟩
    by_cases h : i < n
    · exact hB _ (by omega) _ h
    have : i = n := by omega
    subst i
    by_cases u : t b < t (seed s n)+1
    · have := hC b u
      omega
    · omega

def Odd (h : Int) : Prop := h%2 = 1
def TwiceOdd (h : Int) : Prop := h%4 = 2

/-- The two possible centers and three possible signed steps. -/
theorem cover {t : Int → Nat} (inj : Function.Injective t) (s b : Int) (n : Nat)
    (par : b%2 ≠ s%2) (big : 8*(n:Int) < b)
    (old : ∀ i, i < 2*n → t (seed s i) < t b)
    (distant : ∀ v, 2*b ≤ (v.natAbs : Int) → ∀ i, i < 2*n → t (seed s i) < t v) :
    (∀ i, i < 2*n → Triple t b (b-seed s i)) ∨
    ∃ v : Int, v%4=s%4 ∧ 2*b ≤ (v.natAbs : Int) ∧ t v < t b ∧
      ∀ i, i < 2*n →
        Triple t v (v-seed s i) ∨ Triple t b (b-2*v+seed s i) := by
  let p (x : Int) := x%4 = s%4 ∧ 2*b ≤ (x.natAbs : Int) ∧ t x < t b
  by_cases ex : ∃ x, p x
  · right
    obtain ⟨m,hm⟩ := bounded inj (t b)
    obtain ⟨v,⟨vs,far,vb⟩,extreme⟩ :=
      farthest (p := p) m (fun x hx => hm x hx.2.2) ex
    refine ⟨v,vs,far,vb,fun i hi => ?_⟩
    let u := seed s i
    have ur : u%4 = (s+2)%4 := by unfold u seed; omega
    have range : -b < u ∧ u < 0 := by unfold u seed; omega
    have uv : t u < t v := distant _ far _ hi
    let y := 2*v-u
    let w := 2*b-y
    have ws : w%4=s%4 := by unfold w y; omega
    have large : v.natAbs < w.natAbs := by unfold w y; omega
    have bw : t b < t w := by
      by_cases lt : t w < t b
      · have := extreme w ⟨ws,by omega,lt⟩
        omega
      have ne : t b ≠ t w := fun e => by have := inj e; omega
      omega
    by_cases vy : t v < t y
    · left
      change Triple t v (v-u)
      unfold Triple
      rw [show v-(v-u)=u by omega,show v+(v-u)=y by unfold y; omega]
      exact ⟨uv,vy⟩
    · right
      change Triple t b (b-2*v+u)
      unfold Triple
      rw [show b-(b-2*v+u)=y by unfold y; omega,
          show b+(b-2*v+u)=w by unfold w y; omega]
      exact ⟨by omega,bw⟩
  · left
    intro i hi
    have hu := old i hi
    let u := seed s i
    have ur : u%4 = (s+2)%4 := by unfold u seed; omega
    have neg : u < 0 := by unfold u seed; omega
    have lt : t b < t (2*b-u) := by
      have ne : t b ≠ t (2*b-u) := fun e => by have := inj e; omega
      by_cases h : t (2*b-u) < t b
      · exact False.elim (ex ⟨2*b-u,by omega,by omega,h⟩)
      omega
    change Triple t b (b-u)
    unfold Triple
    rw [show b-(b-u)=u by omega,show b+(b-u)=2*b-u by omega]
    exact ⟨hu,lt⟩

#print axioms cover
end Erdos195.Reflection
