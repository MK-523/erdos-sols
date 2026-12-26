import Std

/-!
Two ordered windows with arbitrary residue priorities modulo m.
A nontrivial odd divisor of m makes an ordered four-term progression
unavoidable. No restrictions are placed within residue classes.
-/
namespace Erdos195.OddRadix

def Witness (t : Int → Nat) : Prop :=
  ∃ a b c d : Int, a ≠ b ∧ a+c = 2*b ∧ b+d = 2*c ∧
    t a < t b ∧ t b < t c ∧ t c < t d

def A (m D x : Int) : Prop := -D-3*m ≤ x ∧ x < 0
def B (m D x : Int) : Prop := D ≤ x ∧ x < 2*D+4*m

/-- A priority is a strict ranking of the m residue classes. -/
structure Priority (t : Int → Nat) (W : Int → Prop) (m : Int) (p : Int → Nat) : Prop where
  sep : ∀ a b, 0 ≤ a → a < m → 0 ≤ b → b < m → p a = p b → a=b
  sort : ∀ a b, W a → W b → p (a%m) < p (b%m) → t a < t b

structure Blocks (t : Int → Nat) (m D : Int) (p q : Int → Nat) : Prop where
  pos : 0 < m
  space : 0 ≤ D
  before : ∀ a b, A m D a → B m D b → t a < t b
  left : Priority t (A m D) m p
  right : Priority t (B m D) m q

theorem add_mod {a b c d m : Int} (h : a%m=b%m) (g : c%m=d%m) :
    (a+c)%m=(b+d)%m := by
  rw [Int.add_emod,Int.add_emod b d m,h,g]

theorem sub_mod {a b c d m : Int} (h : a%m=b%m) (g : c%m=d%m) :
    (a-c)%m=(b-d)%m := by
  rw [Int.sub_emod,Int.sub_emod b d m,h,g]

/-- Realize any modular crossing pattern in the two windows.
    x is the residue of the third point and v is the step modulo m. -/
theorem bridge {t p q : Int → Nat} {m D : Int} (f : Blocks t m D p q)
    (x v : Int)
    (hp : p ((x-2*v)%m) < p ((x-v)%m))
    (hq : q (x%m) < q ((x+v)%m)) : Witness t := by
  have m0 := f.pos
  have d0 := f.space
  let b := (x-v)%m-m
  let s := D+m+(v-D)%m
  have bb : -m ≤ b ∧ b < 0 := by
    have := Int.emod_nonneg (x-v) (by omega : m ≠ 0)
    have := Int.emod_lt_of_pos (x-v) m0
    unfold b
    omega
  have bs : D+m ≤ s ∧ s < D+2*m := by
    have := Int.emod_nonneg (v-D) (by omega : m ≠ 0)
    have := Int.emod_lt_of_pos (v-D) m0
    unfold s
    omega
  have bm : b%m=(x-v)%m := by
    unfold b
    rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod,Int.emod_emod]
  have sm : s%m=v%m := by
    unfold s
    rw [Int.add_emod_emod,show D+m+(v-D)=v+m by omega,Int.add_emod,
      Int.emod_self,Int.add_zero,Int.emod_emod]
  have am : (b-s)%m=(x-2*v)%m := by
    rw [sub_mod bm sm,show x-v-v=x-2*v by omega]
  have cm : (b+s)%m=x%m := by
    rw [add_mod bm sm,show x-v+v=x by omega]
  have dm : (b+s+s)%m=(x+v)%m := add_mod cm sm
  have ha : A m D (b-s) := by unfold A; omega
  have hb : A m D b := by unfold A; omega
  have hc : B m D (b+s) := by unfold B; omega
  have hd : B m D (b+s+s) := by unfold B; omega
  exact ⟨b-s,b,b+s,b+s+s,by omega,by omega,by omega,
    f.left.sort _ _ ha hb (by rw [am,bm]; exact hp),
    f.before _ _ hb hc, f.right.sort _ _ hc hd (by rw [cm,dm]; exact hq)⟩

theorem apart {t p : Int → Nat} {W : Int → Prop} {m : Int}
    (f : Priority t W m p) (x u : Int) (hu : 0 < u) (hm : u < m) :
    p ((x+u)%m) ≠ p (x%m) := by
  have pos : 0 < m := by omega
  intro e
  have eq := f.sep _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos) e
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show x+u-x=u by omega, Int.emod_eq_of_lt (by omega) hm] at eq
  omega

def Up (q : Int → Nat) (m u x : Int) : Prop := q (x%m) < q ((x+u)%m)

/-- Reversing a failed crossing shifts the ascent in the second window. -/
theorem propagate {t p q : Int → Nat} {m D : Int} (f : Blocks t m D p q)
    (no : ¬ Witness t) (u : Int) (hu : 0 < u) (hm : u < m)
    (x : Int) (e : Up q m u x) : Up q m u (x-4*u) := by
  have ne := apart f.left (x-2*u) u hu hm
  rw [show x-2*u+u=x-u by omega] at ne
  have hp : p ((x-u)%m) < p ((x-2*u)%m) := by
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact h
    · exact False.elim (no (bridge f x u h e))
  have ne' := apart f.right (x-4*u) u hu hm
  rcases Nat.lt_or_gt_of_ne ne' with h|h
  · apply False.elim
    apply no
    apply bridge f (x-4*u+u) (-u)
    · rw [show x-4*u+u-2*(-u)=x-u by omega,show x-4*u+u-(-u)=x-2*u by omega]
      exact hp
    · rw [show x-4*u+u+(-u)=x-4*u by omega]
      exact h
  · exact h


theorem iterate {q : Int → Nat} {m u : Int}
    (step : ∀ x, Up q m u x → Up q m u (x-4*u))
    (x : Int) (e : Up q m u x) (k : Nat) : Up q m u (x-u*(4*(k : Int))) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    have eq : x-u*(4*((k.succ : Nat) : Int)) = x-u*(4*(k : Int))-4*u := by
      rw [show ((k.succ : Nat) : Int) = (k : Int)+1 by omega,
        Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_comm u 4]
      omega
    rw [eq]
    exact step _ ih

theorem least (q : Int → Nat) :
    ∃ x, ∀ y, q x ≤ q y := by
  suffices ∀ n : Nat, ∀ a : Int, q a=n → ∃ x, ∀ y, q x ≤ q y from this _ 0 rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a e
    by_cases h : ∀ y, q a ≤ q y
    · exact ⟨a,h⟩
    obtain ⟨y,hy⟩ := Classical.not_forall.mp h
    exact ih (q y) (by omega) y rfl

/-- Any odd divisor h > 1 rules out a four-term-free ranking. -/
theorem odd_divisor {t p q : Int → Nat} {m D : Int} (f : Blocks t m D p q)
    (h : Int) (hh : 1 < h) (odd : h%2=1) (div : h ∣ m) : Witness t := by
  obtain ⟨u,eq⟩ := div
  have m0 := f.pos
  have hu : 0 < u := by
    apply Classical.byContradiction
    intro g
    have : h*u ≤ h*0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at this
    omega
  have hm : u < m := by
    have := Int.mul_lt_mul_of_pos_right hh hu
    rw [Int.one_mul] at this
    omega
  obtain ⟨x,hx⟩ := least (fun z => q (z%m))
  have e : Up q m u x := by
    have a : q (x%m) ≤ q ((x+u)%m) := hx (x+u)
    have b := apart f.right x u hu hm
    unfold Up
    omega
  apply Classical.byContradiction
  intro no
  have step := propagate f no u hu hm
  have inverse : ∃ k : Nat, ∃ l : Int, 4*(k : Int)=1+h*l := by
    by_cases r : h%4=3
    · exact ⟨((h+1)/4).toNat,1,by omega⟩
    · exact ⟨((3*h+1)/4).toNat,3,by omega⟩
  obtain ⟨k,l,hk⟩ := inverse
  have endpt : x-u*(4*(k : Int)) = (x-u)+m*(-l) := by
    rw [hk,Int.mul_add,Int.mul_one,← Int.mul_assoc u h l,Int.mul_comm u h,
      ← eq,Int.mul_neg]
    omega
  have a := iterate step x e k
  unfold Up at a
  rw [endpt,show x-u+m*(-l)+u=x+m*(-l) by omega,
    Int.add_mul_emod_self_left,Int.add_mul_emod_self_left] at a
  exact Nat.not_lt_of_le (hx (x-u)) a

#print axioms odd_divisor
end Erdos195.OddRadix
