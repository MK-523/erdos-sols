import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Triad357.Starts
open Finset
variable {n k u v w : ℕ} {S : ℕ → ℕ}

def gain (S : ℕ → ℕ) (n w i j : ℕ) : Prop :=
  i < j ∧ j ≤ w ∧ 3*n + 5*S i < 5*S j ∧ S j ≤ n+S i ∧
    (5*(S j-S (j-1)) ≤ n → S j ≤ n+S (i-3))

/-- Nine terms immediately following i control the sum of the three before it. -/
lemma compare (mono : Monotone S)
    (conv : ∀ i j, i ≤ j → j < w → S (i+1)-S i ≤ S (j+1)-S j)
    (vw : v ≤ w) (cap : 5*S v ≤ 3*n)
    {i : ℕ} (lo : 3 ≤ i) (hi : i+9 ≤ v) :
    5*S i ≤ n+5*S (i-3) := by
  let a := S (i+1)-S i
  have lower (d : ℕ) (h : i+d ≤ v) : S i + d*a ≤ S (i+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have step : a ≤ S (i+d+1)-S (i+d) := conv _ _ (by omega) (by omega)
      have := mono (show i+d ≤ i+d+1 by omega)
      have := ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc i d 1]
      omega
  have upper (d : ℕ) (h : d ≤ 3) : S i ≤ S (i-d)+d*a := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := ih (by omega)
      have q : S (i-(d+1)+1)-S (i-(d+1)) ≤ a := conv _ _ (by omega) (by omega)
      rw [show i-(d+1)+1=i-d by omega] at q
      rw [Nat.succ_mul]
      omega
  have b := (lower 9 hi).trans (mono hi)
  have := upper 3 (by decide)
  omega


theorem crossing (mono : Monotone S)
    (conv : ∀ i j, i ≤ j → j < w → S (i+1)-S i ≤ S (j+1)-S j)
    (small : ∀ h < w, 4*(S (h+1)-S h) ≤ n)
    (vw : v ≤ w) (cap : 5*S v ≤ 3*n) (many : 6*n < 5*S w)
    {i : ℕ} (lo : 3 ≤ i) (hi : i+9 ≤ v) :
    ∃ j, gain S n w i j := by
  have cmp := compare mono conv vw cap lo hi
  have lim := mono (show i ≤ v by omega)
  have ok : 3*n+5*S i < 5*S w := by omega
  have has : ∃ j, 3*n+5*S i < 5*S j := ⟨w,ok⟩
  let j := Nat.find has
  have val : 3*n+5*S i < 5*S j := Nat.find_spec has
  have bound : j ≤ w := Nat.find_min' has ok
  have ij : i < j := lt_of_not_ge fun bad => by have := mono bad; omega
  have prev : ¬ 3*n+5*S i < 5*S (j-1) := Nat.find_min has (show j-1 < j by omega)
  have step := small (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at step
  exact ⟨j,ij,bound,val,by omega,by intro; omega⟩

theorem count (mono : Monotone S)
    (conv : ∀ i j, i ≤ j → j < w → S (i+1)-S i ≤ S (j+1)-S j)
    (small : ∀ h < w, 4*(S (h+1)-S h) ≤ n)
    (vw : v ≤ w) (cap : 5*S v ≤ 3*n) (many : 6*n < 5*S w)
    (uniq : ∀ i j p q, i < j → j ≤ w → p < q → q ≤ w →
      S j-S i = S q-S p → i = p) :
    ∃ B : Finset ℕ, v ≤ B.card+11 ∧
      ∀ d ∈ B, ∃ i j, 3 ≤ i ∧ i < v ∧ gain S n w i j ∧ d = S j-S i := by
  classical
  let I := Ico 3 (v-8)
  have choose_j (i) (h : i ∈ I) : ∃ j, gain S n w i j :=
    crossing mono conv small vw cap many (mem_Ico.mp h).1 (by have := (mem_Ico.mp h).2; omega)
  let J (i : ℕ) := if h : i ∈ I then (choose_j i h).choose else 0
  have winner (i) (h : i ∈ I) : gain S n w i (J i) := by
    unfold J
    rw [dif_pos h]; exact (choose_j i h).choose_spec
  let f := fun i => S (J i)-S i
  have inj : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi p hp eq
    have a := winner i hi
    have b := winner p hp
    exact uniq _ _ _ _ a.1 a.2.1 b.1 b.2.1 eq
  refine ⟨I.image f,?_,?_⟩
  · rw [card_image_iff.mpr inj,show I.card = v-8-3 from Nat.card_Ico _ _]
    omega
  intro d hd
  obtain ⟨i,h,rfl⟩ := mem_image.mp hd
  exact ⟨i,J i,(mem_Ico.mp h).1,by have := (mem_Ico.mp h).2; omega,winner i h,rfl⟩

/-- Algebra after the standard price estimates, using distinct extra slots. -/
theorem headroom {P D B : ℕ}
    (price : 26*n ≤ 75*P + 75*184)
    (fund : 12*k + P + 6*D + 6*B ≤ 6*n + 12*u + 72)
    (ends : 2*u ≤ 2*v+D+1)
    (starts : v ≤ B+11) :
    450*k ≤ 212*n + 225*v + 12300 := by omega

/-- The alternative when the small terms have too little total weight. -/
theorem few {P PF PB PW H R : ℕ}
    (total : P = PF+PW+6*R)
    (slow : 33*n ≤ 400*PB+35600)
    (fast : 11*n ≤ 100*PW+6600)
    (a : 12*H+PB ≤ PF+6)
    (vac : n ≤ 16*(4*H+6*R+27))
    (price : 26*n ≤ 75*P + 75*184)
    (fund : 12*k + P + 6*R ≤ 6*n + 12*u + 72 + 18*w) :
    5400*k + 5*n ≤ 2544*n + 5400*u + 8100*w + 124200 := by omega

#print axioms crossing
#print axioms count
#print axioms headroom
#print axioms few

theorem double_gain (mono : Monotone S)
    (small : ∀ h < w, 4*(S (h+1)-S h) ≤ n)
    (many : 8*n < 5*S w)
    {i j : ℕ} (h : gain S n w i j) (cap : 5*S i ≤ 3*n)
    (fit : 20*S i ≤ n + 20*S (i-3)) (light : 4*S j ≤ 4*S i+3*n) :
    gain S n w i (j+1) := by
  obtain ⟨ij,jw,big,_,_⟩ := h
  have low : j < w := lt_of_le_of_ne jw fun e => by subst j; omega
  have := small j low
  have := mono (show j ≤ j+1 by omega)
  refine ⟨by omega,low,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel]
  omega

theorem separate (mono : Monotone S) {i j p q : ℕ} (l : i ≤ p)
    (a : 4*S i + 3*n < 4*S j) (b : 4*S p + 3*n < 4*S q)
    (c : 5*S (j-1) ≤ 3*n+5*S i) (d : 5*S (q-1) ≤ 3*n+5*S p)
    (up : 20*S j ≤ 20*S i+17*n) :
    (j = q ∧ 10*S p ≤ 10*S i+n) ∨ (j < q ∧ 20*S i+3*n < 20*S p) := by
  rcases lt_trichotomy j q with x|x|x
  · have := mono (show j ≤ q-1 by omega)
    right; omega
  · subst q; left; omega
  · have := mono (show q ≤ j-1 by omega)
    have := mono l
    omega


theorem narrow {i j p q : ℕ}
    (a : 32*S p+27*n < 32*S q)
    (b : 20*S j ≤ 20*S i+17*n)
    (d : 5*S (q-1) ≤ 3*n+5*S p)
    (z : 32*S i+27*n < 32*S j)
    (same : 5*S p ≤ 5*S i+n) (mono : Monotone S) (le : j ≤ q) :
    j = q ∧ 160*S p ≤ 160*S i+n := by
  rcases le.eq_or_lt with h|h
  · subst q; omega
  · have := mono (show j ≤ q-1 by omega); omega

theorem credit {P PF PB PW H R Y A D B : ℕ}
    (total : P = PF+PW+6*R)
    (slow : 33*n ≤ 400*PB+35600)
    (fast : 11*n ≤ 100*PW+6600)
    (full : 11*n ≤ 50*PF+4450)
    (a : 12*H+PB+6*Y ≤ PF+6)
    (vac : n ≤ 16*(4*H+6*R+27))
    (ends : 2*u ≤ 2*v+D+1)
    (starts : 2*v ≤ B+A+76)
    (fund : 12*k + P + 6*D + 6*B ≤ 6*n + 12*u + 72)
    {Z : ℕ} (split : A = Y+Z) :
    1350*k ≤ 636*n + 450*A + 225*Z + 80775 := by omega

#print axioms double_gain
#print axioms separate
#print axioms narrow
#print axioms credit
end Triad357.Starts

