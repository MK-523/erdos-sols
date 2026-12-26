import GapPairs

/-! Triple-free padding implies the whole binary window test. -/
namespace Erdos195.GapSpectrum
set_option maxHeartbeats 2000000

def Clean (t : Int → Nat) (l r : Int) : Prop :=
  ∀ a b c, l ≤ a → c ≤ r → a < b → a+c=2*b →
    (t a < t b ↔ t c < t b)

theorem toggle2 {t : Int → Nat} {l r : Int} (clean : Clean t l r)
    (inj : Function.Injective t) (x d : Int) (p : 0 < d)
    (lo : l ≤ x) (hi : x+3*d ≤ r) :
    t x < t (x+d) ↔ t (x+2*d) < t (x+3*d) := by
  have a := clean x (x+d) (x+2*d) lo (by omega) (by omega) (by omega)
  have b := clean (x+d) (x+2*d) (x+3*d) (by omega) hi (by omega) (by omega)
  have u : t (x+d) ≠ t (x+2*d) := fun h => by have := inj h; omega
  have v : t (x+2*d) ≠ t (x+3*d) := fun h => by have := inj h; omega
  omega

theorem walk {t : Int → Nat} {l r : Int} (clean : Clean t l r)
    (inj : Function.Injective t) (x y d : Int) (p : d=1 ∨ d=2)
    (lo : l ≤ x) (xy : x ≤ y) (hi : y+d ≤ r)
    (same : (d=1 → (y-x)%2=0) ∧ (d=2 → (y-x)%4=0)) :
    t x < t (x+d) ↔ t y < t (y+d) := by
  generalize e : (y-x).toNat = k
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases a : y=x
    · subst y; rfl
    have lt : x ≤ y-2*d := by rcases p with rfl|rfl <;> omega
    have q := ih (y-2*d-x).toNat (by omega) (y-2*d) lt (by omega)
      (by rcases p with rfl|rfl <;> omega) rfl
    have h := toggle2 clean inj (y-2*d) d (by omega) (by omega) (by omega)
    rw [show y-2*d+2*d=y by omega,show y-2*d+3*d=y+d by omega] at h
    exact q.trans h

theorem oddSpan {t : Int → Nat} {l r : Int} (clean : Clean t l r)
    (inj : Function.Injective t) (x h : Int) (p : 0 < h) (odd : h%2=1)
    (lo : l ≤ x) (hi : x+2*h ≤ r) :
    t x < t (x+h) ↔ t x < t (x+1) := by
  generalize e : h.toNat = k
  induction k using Nat.strongRecOn generalizing x h with
  | ind k ih =>
    by_cases u : h=1
    · subst h; rfl
    have m := ih (h-2).toNat (by omega) (x+2) (h-2)
      (by omega) (by omega) (by omega) (by omega) rfl
    rw [show x+2+(h-2)=x+h by omega] at m
    have adj := toggle2 clean inj x 1 (by omega) lo (by omega)
    rw [show x+2*1=x+2 by omega, show x+3*1=x+2+1 by omega] at adj
    have a := clean x (x+h) (x+2*h) lo hi (by omega) (by omega)
    have b := clean (x+2) (x+h) (x+2*h-2) (by omega) (by omega) (by omega) (by omega)
    have c := walk clean inj x (x+2*h-2) 2 (by omega) lo (by omega) (by omega) (by omega)
    rw [show x+2*h-2+2=x+2*h by omega] at c
    have ne : t x ≠ t (x+2) := fun e => by have := inj e; omega
    have nf : t (x+2*h) ≠ t (x+2*h-2) := fun e => by have := inj e; omega
    omega

theorem innerParity {t : Int → Nat} {l r : Int} (clean : Clean t l r)
    (inj : Function.Injective t) (m : Int) (a : l+2 ≤ m) (b : 2*m-l ≤ r) :
    ∃ i, Pref t l m i := by
  let i := if t l < t (l+1) then l%2 else (l+1)%2
  have rule : ∀ x, l ≤ x → x ≤ m → (t x < t (x+1) ↔ x%2=i) := by
    intro x lx xm
    by_cases p : (x-l)%2=0
    · have h := walk clean inj l x 1 (by omega) (by omega) lx (by omega) (by omega)
      unfold i
      split <;> omega
    · have h := walk clean inj (l+1) x 1 (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have j := clean l (l+1) (l+1+1) (by omega) (by omega) (by omega) (by omega)
      have ne : t (l+1) ≠ t (l+1+1) := fun e => by have := inj e; omega
      unfold i
      split <;> omega
  refine ⟨i,by unfold i; split <;> omega,by unfold i; split <;> omega,?_⟩
  intro x y xl xm yl ym e f
  by_cases h : x < y
  · have o := oddSpan clean inj x (y-x) (by omega) (by omega) xl (by omega)
    rw [show x+(y-x)=y by omega] at o
    exact o.mpr ((rule _ xl xm).mpr e)
  · have o := oddSpan clean inj y (x-y) (by omega) (by omega) yl (by omega)
    rw [show y+(x-y)=x by omega] at o
    have ne : t x ≠ t y := fun e => by have := inj e; omega
    have q := rule _ yl ym
    omega

structure Padded (t : Int → Nat) (n : Int) : Prop where
  inj : Function.Injective t
  left : Clean (fun z => t (-z)) 1 (6*n-6)
  right : Clean t n (7*n-7)
  ab : ∀ x y, 0 ≤ x → x < n → -6*n+6 ≤ y → y < 0 → t x < t y
  ac : ∀ x y, 0 ≤ x → x < n → n ≤ y → y ≤ 7*n-7 → t x < t y
  bc : ∀ x y, -6*n+6 ≤ x → x < 0 → n ≤ y → y ≤ 7*n-7 → t x < t y

theorem Padded.frame {t n} (p : Padded t n) (size : 5 ≤ n) : Frame t n := by
  refine ⟨p.inj,?_,innerParity p.right p.inj (3*n) (by omega) (by omega),?_,?_,?_⟩
  · obtain ⟨i,h,k,f⟩ := innerParity p.left
      (fun x y e => by have h : -x = -y := p.inj e; omega) (2*n) (by omega) (by omega)
    refine ⟨i,h,k,?_⟩
    intro x y lx ux ly uy a b
    have w := f (-x) (-y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa using w
  · intro x y a b c d; exact p.ab x y a b (by omega) d
  · intro x y a b c d; exact p.ac x y a b c (by omega)
  · intro x y a b c d; exact p.bc x y (by omega) b c (by omega)

theorem Padded.next {t n} (p : Padded t n) (i : Int) (bit : i=0 ∨ i=1) :
    Padded (fun z => t (2*z+i)) ((n+1-i)/2) := by
  constructor
  · intro x y e
    have h : 2*x+i=2*y+i := p.inj e
    omega
  · intro a b c x y h k
    have w := p.left (2*a-i) (2*b-i) (2*c-i) (by omega) (by omega) (by omega) (by omega)
    simpa only [show -(2*a-i) = 2*(-a)+i by omega,show -(2*b-i) = 2*(-b)+i by omega,
      show -(2*c-i) = 2*(-c)+i by omega] using w
  · intro a b c x y h k
    exact p.right (2*a+i) (2*b+i) (2*c+i) (by omega) (by omega) (by omega) (by omega)
  · intro x y a b c d
    exact p.ab _ _ (by omega) (by omega) (by omega) (by omega)
  · intro x y a b c d
    exact p.ac _ _ (by omega) (by omega) (by omega) (by omega)
  · intro x y a b c d
    exact p.bc _ _ (by omega) (by omega) (by omega) (by omega)

theorem Padded.tower {t n} (p : Padded t n) : Tower t n := by
  intro v m path size
  suffices h : Padded v m from h.frame size
  clear size
  induction path with
  | root => exact p
  | next prev i hi ih => exact ih.next i hi

#print axioms oddSpan
#print axioms Padded.tower
end Erdos195.GapSpectrum
