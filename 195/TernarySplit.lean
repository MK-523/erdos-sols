import Std

/-!
An arbitrary first and third window. In the middle window the only
assumption is separation of ONE residue modulo three from the other two.
-/
namespace Erdos195.TernarySplit

abbrev Rel := Int → Int → Prop

def A (n x : Int) : Prop := 0 ≤ x ∧ x < n
def B (M x : Int) : Prop := -M ≤ x ∧ x < 0
def C (n x : Int) : Prop := n ≤ x ∧ x ≤ 2*n

def Before (R : Rel) (P Q : Int → Prop) : Prop :=
  ∀ x y, P x → Q y → R x y

def Last (R : Rel) (M r : Int) : Prop :=
  ∀ x y, B M x → B M y → x%3 ≠ r → y%3 = r → R x y

def Four (R : Rel) : Prop :=
  ∃ a b c d : Int, a ≠ b ∧ a+c=2*b ∧ b+d=2*c ∧ R a b ∧ R b c ∧ R c d

structure Strict (R : Rel) : Prop where
  total : ∀ a b, a ≠ b → R a b ∨ R b a
  trans : ∀ a b c, R a b → R b c → R a c

variable {R : Rel} {M n r : Int}

/-- The endpoints' comparisons force the middle pair in reverse. -/
theorem reverse_pair (ord : Strict R) (no : ¬Four R)
    (a b c d : Int) (ne : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : R a b) (cd : R c d) : R c b := by
  rcases ord.total b c (by omega) with h|h
  · exact False.elim (no ⟨a,b,c,d,ne,ac,bd,ab,h,cd⟩)
  · exact h

/-- Two progressions through a common point force a comparison within one
    of the early residues. The exterior points can be in either window. -/
theorem force (ord : Strict R) (no : ¬Four R) (later : Last R M r)
    (y s z : Int) (hy : 0 < y) (hs : 0 < s) (hz : 0 ≤ z)
    (bound : 3*y+2*z ≤ M) (low : 0 < 2*s-z) (high : 2*s-z ≤ M)
    (ne : (-y)%3 ≠ r) (step : s%3=0) (base : z%3=r)
    (old : R z (-y)) (new : R (z-2*s) (y+2*z-3*s)) :
    R (-(y+s)) (-y) := by
  have e : R (-(2*y+z)) (-(3*y+2*z)) := by
    apply later <;> (try unfold B) <;> omega
  have e' : R (-(y+s)) (z-2*s) := by
    apply later <;> (try unfold B) <;> omega
  have a := reverse_pair ord no z (-y) (-(2*y+z)) (-(3*y+2*z))
    (by omega) (by omega) (by omega) old e

  have diff : -(2*y+z) ≠ -(y+s) := by omega
  rcases ord.total _ _ diff with b|b
  · exact False.elim (no ⟨_,_,_,_,diff,by omega,by omega,b,e',new⟩)
  · exact ord.trans _ _ _ b a

theorem chain (no : ¬ Four R) (y s : Int) (hs : 0 < s)
    (h : ∀ a, (a=y ∨ a=y+s ∨ a=y+2*s) → R (-(a+s)) (-a)) : False := by
  have a := h y (by omega)
  have b := h (y+s) (by omega)
  have c := h (y+2*s) (by omega)
  rw [show y+s+s=y+2*s by omega] at b
  exact no ⟨_,_,_,_,by omega,by omega,by omega,c,b,a⟩

theorem separated_last (ord : Strict R) (hn : n ≥ 29) (hm : 3*n+52 ≤ M)
    (ab : Before R (A n) (B M)) (bc : Before R (B M) (C n))
    (hr : 0 ≤ r ∧ r ≤ 2) (later : Last R M r) : Four R := by
  apply Classical.byContradiction
  intro no
  have choose : ∃ y : Int, n+9 ≤ y ∧ y ≤ n+10 ∧ (-y)%3 ≠ r := by
    by_cases e : (-(n+9))%3=r
    · exact ⟨n+10,by omega,by omega,by omega⟩
    · exact ⟨n+9,by omega,by omega,e⟩
  obtain ⟨y,lo,hi,ne⟩ := choose
  apply chain no y 3 (by omega)
  intro a ha
  apply force ord no later a 3 r <;> (try omega)
  · apply ab <;> simp only [A,B] <;> omega
  · apply bc <;> simp only [B,C] <;> omega


theorem separated_first (ord : Strict R) (hn : n ≥ 29) (hm : 5*(n-1) ≤ M)
    (ab : Before R (C n) (B M)) (bc : Before R (B M) (A n))
    (hr : 0 ≤ r ∧ r ≤ 2) (later : Last R M r) : Four R := by
  apply Classical.byContradiction
  intro no
  let s := 3*((2*n+8)/9)
  have sb : 2*n ≤ 3*s ∧ 3*s ≤ 2*n+8 ∧ s%3=0 := by unfold s; omega
  have choose : ∃ y : Int, 1 ≤ y ∧ y ≤ 2 ∧ (-y)%3 ≠ r := by
    by_cases e : (-1 : Int)%3=r
    · exact ⟨2,by omega,by omega,by omega⟩
    · exact ⟨1,by omega,by omega,e⟩
  obtain ⟨y,lo,hi,ne⟩ := choose
  have pair (a : Int) (ha : a=y ∨ a=y+s) : R (-(a+s)) (-a) := by
    have point : ∃ z : Int, C n z ∧ z%3=r ∧ 3*a+2*z ≤ M ∧
        0 < 2*s-z ∧ A n (a+2*z-3*s) := by
      unfold A C
      rcases ha with e|e
      · let w := (3*s+1)/2
        exact ⟨w+(r-w)%3,by unfold w; omega⟩
      · exact ⟨n+(r-n)%3,by omega⟩
    obtain ⟨z,hz,ez,bz,lz,hx⟩ := point
    have z0 := hz.1
    apply force ord no later a s z (by omega) (by omega) (by omega)
      bz lz (by omega) (by omega) sb.2.2 ez
    · exact ab _ _ hz (by unfold B; omega)
    · exact bc _ _ (by unfold B; omega) hx
  have a := pair y (by omega)
  have b := pair (y+s) (by omega)
  have c := bc (-y) (s-y) (by unfold B; omega) (by unfold A; omega)
  exact no ⟨_,_,_,_,by omega,by omega,by omega,b,a,c⟩

theorem ternary (t : Int → Nat) (inj : Function.Injective t)
    (hn : n ≥ 29) (hm : 5*(n-1) ≤ M)
    (ab : Before (fun x y => t x < t y) (A n) (B M))
    (bc : Before (fun x y => t x < t y) (B M) (C n))
    (hr : 0 ≤ r ∧ r ≤ 2)
    (split : Last (fun x y => t x < t y) M r ∨ Last (fun x y => t y < t x) M r) :
    Four (fun x y => t x < t y) := by
  rcases split with h|h
  · have ord : Strict (fun x y => t x < t y) :=
      ⟨fun _ _ ne => Nat.lt_or_gt_of_ne (fun e => ne (inj e)),
        fun _ _ _ a b => Nat.lt_trans a b⟩
    exact separated_last ord hn (by omega) ab bc hr h
  · have ord : Strict (fun x y => t y < t x) :=
      ⟨fun _ _ ne => Nat.lt_or_gt_of_ne (fun e => ne (inj e.symm)),
        fun _ _ _ a b => Nat.lt_trans b a⟩
    have g := separated_first ord hn hm (fun _ _ a b => bc _ _ b a)
      (fun _ _ a b => ab _ _ b a) hr h
    obtain ⟨a,b,c,d,ne,e,f,x,y,z⟩ := g
    exact ⟨d,c,b,a,by omega,by omega,by omega,z,y,x⟩

#print axioms ternary
end Erdos195.TernarySplit
