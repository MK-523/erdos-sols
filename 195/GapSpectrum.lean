import Std

/-! Gap obstruction for nonbinary repairs of the first block. -/
namespace Erdos195.GapSpectrum

def Run (t : Int → Nat) (a h : Int) : Prop :=
  t a < t (a+h) ∧ t (a+h) < t (a+2*h) ∧ t (a+2*h) < t (a+3*h)

def NoUp (t : Int → Nat) := ∀ a h, 0 < h → ¬Run t a h

def Pref (t : Int → Nat) (l r i : Int) : Prop :=
  0 ≤ i ∧ i ≤ 1 ∧ ∀ x y : Int, l ≤ x → x ≤ r → l ≤ y → y ≤ r →
    x%2=i → y%2 ≠ i → t x < t y

structure Frame (t : Int → Nat) (n : Int) : Prop where
  inj : Function.Injective t
  left : ∃ i, Pref t (-2*n) (-1) i
  right : ∃ i, Pref t n (3*n) i
  ab : ∀ x y, 0 ≤ x → x < n → -2*n ≤ y → y < 0 → t x < t y
  ac : ∀ x y, 0 ≤ x → x < n → n ≤ y → y ≤ 3*n → t x < t y
  bc : ∀ x y, -2*n ≤ x → x < 0 → n ≤ y → y ≤ 3*n → t x < t y

theorem opposite {t : Int → Nat} {n i j : Int} (hn : 5 ≤ n) (fr : Frame t n)
    (no : NoUp t) (p : Pref t (-2*n) (-1) i) (q : Pref t n (3*n) j) : i ≠ j := by
  intro e
  subst j
  let b := -1-i
  let s := n+3-n%2
  obtain ⟨l,r,v⟩ := p
  apply no (b-s) s (by unfold s; omega)
  unfold Run
  rw [show b-s+s=b by omega,show b-s+2*s=b+s by omega,show b-s+3*s=b+2*s by omega]
  refine ⟨v _ _ ?_ ?_ ?_ ?_ ?_ ?_,fr.bc _ _ ?_ ?_ ?_ ?_,q.2.2 _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (try unfold b) <;> (try unfold s) <;> omega

theorem window {t : Int → Nat} {n u : Int} (fr : Frame t n) (no : NoUp t)
    (odd : u%2=1) (low : u+2 ≤ n) (high : n ≤ 3*u-2) :
    ∃ a, Run t a (-u) := by
  obtain ⟨i,p⟩ := fr.left
  obtain ⟨j,q⟩ := fr.right
  have e := opposite (by omega) fr no p q
  obtain ⟨pi,qi,h⟩ := p
  obtain ⟨pj,qj,g⟩ := q
  let l := max 0 (n-2*u)
  let b := l + (j-l)%2
  have geo : 0 ≤ b ∧ b < u ∧ b+u < n ∧ n ≤ b+2*u ∧ b%2=j := by
    have pl : 0 ≤ l ∧ n-2*u ≤ l ∧ l ≤ u-2 ∧ l ≤ n-u-2 := by unfold l; omega
    unfold b
    omega
  have a : t (b+u) < t b := by
    have neq : t (b+u) ≠ t b := fun e => by have := fr.inj e; omega
    apply Nat.lt_of_not_ge
    intro le
    apply no b u (by omega)
    exact ⟨by omega,fr.ac _ _ (by omega) (by omega) (by omega) (by omega),
      g _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨b+u,?_⟩
  unfold Run
  rw [show b+u+ -u=b by omega,show b+u+2*(-u)=b-u by omega,show b+u+3*(-u)=b-2*u by omega]
  exact ⟨a,fr.ab _ _ (by omega) (by omega) (by omega) (by omega),
    h _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- A path down the binary tree. A child receives the initial interval
on its own ray with the corresponding rounded half length. -/
inductive Path (t : Int → Nat) (n : Int) : (Int → Nat) → Int → Prop where
  | root : Path t n t n
  | next {v m} (prev : Path t n v m) (r : Int) (hr : r=0 ∨ r=1) :
      Path t n (fun x => v (2*x+r)) ((m+1-r)/2)

def Tower (t : Int → Nat) (n : Int) : Prop :=
  ∀ v m, Path t n v m → 5 ≤ m → Frame v m

theorem follow {t : Int → Nat} {n : Int} (r : Int) (hr : r=0 ∨ r=1)
    (h : Tower t n) : Tower (fun x => t (2*x+r)) ((n+1-r)/2) := by
  intro v m path size
  refine h v m ?_ size
  clear size
  induction path with
  | root => exact .next .root r hr
  | next _ s hs ih => exact .next ih s hs

theorem recur {t : Int → Nat} (no : NoUp t) (r : Int) : NoUp (fun x => t (2*x+r)) := by
  intro a h p e
  apply no (2*a+r) (2*h) (by omega)
  unfold Run at *
  simpa only [show 2*(a+h)+r=2*a+r+2*h by omega,
    show 2*(a+2*h)+r=2*a+r+2*(2*h) by omega,
    show 2*(a+3*h)+r=2*a+r+3*(2*h) by omega] using e

def Hit (t : Int → Nat) (u : Int) : Prop :=
  ∃ j : Nat, ∃ a, Run t a (-((2:Int)^j*u))

theorem lift {t : Int → Nat} {u r : Int} (q : Hit (fun x => t (2*x+r)) u) : Hit t u := by
  obtain ⟨j,a,p⟩ := q
  refine ⟨j+1,2*a+r,?_⟩
  rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]
  generalize (2:Int)^j*u=z at *
  unfold Run at *
  simpa only [show 2*(a+ -z)+r=2*a+r+ -(2*z) by omega,
    show 2*(a+2*(-z))+r=2*a+r+2*(-(2*z)) by omega,
    show 2*(a+3*(-z))+r=2*a+r+3*(-(2*z)) by omega] using p

theorem spectrum {t : Int → Nat} {n u : Int} (tow : Tower t n) (no : NoUp t)
    (odd : u%2=1) (large : 5 ≤ u) (size : u+2 ≤ n) : Hit t u := by
  generalize e : n.toNat = N
  induction N using Nat.strongRecOn generalizing t n with
  | ind N ih =>
    by_cases le : n ≤ 3*u-2
    · obtain ⟨a,p⟩ := window (tow t n .root (by omega)) no odd size le
      exact ⟨0,a,by simpa using p⟩
    · exact lift (ih ((n+1-0)/2 : Int).toNat (by omega)
        (follow 0 (.inl rfl) tow) (recur no 0) (by omega) rfl)

theorem thrice {t : Int → Nat} {n : Int} (tow : Tower t n) (no : NoUp t)
    (size : 5 ≤ n) : Hit t 3 ∨ ∃ k : Nat, n=(2:Int)^k := by
  generalize e : n.toNat = N
  induction N using Nat.strongRecOn generalizing t n with
  | ind N ih =>
    by_cases le : n ≤ 7
    · obtain ⟨a,p⟩ := window (tow t n .root size) no (u:=3) (by decide) size le
      exact .inl ⟨0,a,by simpa using p⟩
    by_cases eight : n=8
    · exact .inr ⟨3,by omega⟩
    rcases ih ((n+1-0)/2 : Int).toNat (by omega) (follow 0 (.inl rfl) tow)
      (recur no 0) (by omega) rfl with hit|⟨j,c⟩
    · exact .inl (lift hit)
    by_cases even : n%2=0
    · exact .inr ⟨j+1,by rw [Int.pow_succ]; omega⟩
    by_cases nine : n=9
    · subst n
      have low : (9+1-0 : Int)/2 = 5 := by decide
      have h := window ((follow 0 (.inl rfl) tow) _ _ .root (by omega))
        (recur no 0) (u:=3) (by decide) (by omega) (by omega)
      obtain ⟨a,p⟩ := h
      exact .inl (lift (r:=0) ⟨0,a,by simpa using p⟩)
    rcases ih ((n+1-1)/2 : Int).toNat (by omega) (follow 1 (.inr rfl) tow)
      (recur no 1) (by omega) rfl with hit|⟨k,d⟩
    · exact .inl (lift hit)
    cases j with
    | zero => simp at c; omega
    | succ j =>
      cases k with
      | zero => simp at d; omega
      | succ k => rw [Int.pow_succ] at c d; omega

#print axioms spectrum
#print axioms thrice
end Erdos195.GapSpectrum
