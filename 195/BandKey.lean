import Std

/-!
Width n selects the rank interval [2^n, 2^(n+1)). Within that
interval compare the n low bits of the integer from least significant
to most significant. At every bit prefer zero for even widths and one
for odd widths. Negative inputs use Euclidean division.
-/
namespace Erdos195.BandKey

def key (p : Nat) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, x =>
    (if x%2 = (p : Int) then 0 else 2^n) + key p n (x/2)

def rank (width : Int → Nat) (x : Int) : Nat :=
  2^(width x) + key (width x % 2) (width x) x

theorem below (p n : Nat) (x : Int) : key p n x < 2^n := by
  induction n generalizing x with
  | zero => simp [key]
  | succ n ih =>
    have := ih (x/2)
    rw [key, Nat.pow_succ]
    split <;> omega

theorem bands (w : Int → Nat) (x y : Int) (h : w x < w y) : rank w x < rank w y := by
  have step : 2^(w x+1) ≤ (2:Nat)^(w y) :=
    Nat.pow_le_pow_right (by omega) h
  rw [Nat.pow_succ] at step
  have := below (w x % 2) (w x) x
  unfold rank
  omega

theorem mono (w : Int → Nat) (x y : Int) (h : rank w x < rank w y) : w x ≤ w y :=
  Nat.le_of_not_gt (fun e => Nat.lt_asymm h (bands w y x e))

/-- Coinciding keys of distinct inputs require a gap larger than n. -/
theorem separated (p n : Nat) (hp : p ≤ 1) (x y : Int) (ne : x ≠ y)
    (eq : key p n x = key p n y) : n < (x-y).natAbs := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    have h1 := below p n (x/2)
    have h2 := below p n (y/2)
    rw [key,key] at eq
    have both : x%2 = y%2 ∧ key p n (x/2) = key p n (y/2) := by
      split at eq <;> split at eq <;> omega
    have := ih (x/2) (y/2) (by omega) both.2
    omega

theorem inj (w : Int → Nat) (big : ∀ x, 2*x.natAbs ≤ w x) :
    Function.Injective (rank w) := by
  intro x y eq
  have e : w x = w y := by
    rcases Nat.lt_trichotomy (w x) (w y) with h|h|h
    · have := bands w x y h
      omega
    · exact h
    · have := bands w y x h
      omega
  apply Classical.byContradiction
  intro ne
  unfold rank at eq
  rw [e] at eq
  have := separated (w y % 2) (w y) (by omega) x y ne (Nat.add_left_cancel eq)
  have := big x
  have := big y
  omega

/-- Different low bits decide the comparison. Identical bits allow
both numbers to be halved. -/
theorem compare_bit (p n : Nat) (hp : p ≤ 1) (x y : Int)
    (lt : key p (n+1) x < key p (n+1) y) :
    (x%2=(p : Int) ∧ y%2 ≠ (p : Int)) ∨
    (x%2=y%2 ∧ key p n (x/2) < key p n (y/2)) := by
  have := below p n (x/2)
  have := below p n (y/2)
  rw [key,key] at lt
  split at lt <;> split at lt <;> omega

theorem no_three (p n : Nat) (hp : p ≤ 1) (a b c : Int)
    (ac : a+c = 2*b) (ab : key p n a < key p n b)
    (bc : key p n b < key p n c) : False := by
  induction n generalizing a b c with
  | zero => simp [key] at ab
  | succ n ih =>
    rcases compare_bit p n hp a b ab with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases compare_bit p n hp b c bc with ⟨s,t⟩|⟨s,t⟩
    · omega
    · omega
    · omega
    · exact ih (a/2) (b/2) (c/2) (by omega) v t

/-- Opposite bit preferences prevent two increasing outer comparisons
even when the widths are different. -/
theorem opposite (p q n m : Nat) (hp : p ≤ 1) (hq : q ≤ 1) (ne : p ≠ q)
    (a b c d : Int) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : key p n a < key p n b) (cd : key q m c < key q m d) : False := by
  induction n generalizing m a b c d with
  | zero => simp [key] at ab
  | succ n ih =>
    cases m with
    | zero => simp [key] at cd
    | succ m =>
      rcases compare_bit p n hp a b ab with ⟨u,v⟩|⟨u,v⟩ <;>
        rcases compare_bit q m hq c d cd with ⟨s,t⟩|⟨s,t⟩
      · omega
      · omega
      · omega
      · exact ih m (a/2) (b/2) (c/2) (d/2) (by omega) (by omega) v t

theorem triple (w : Int → Nat) (a b c : Int) (ac : a+c=2*b)
    (ab : rank w a < rank w b) (bc : rank w b < rank w c)
    (u : w a=w b) (v : w b=w c) : False := by
  unfold rank at ab bc
  rw [u] at ab
  rw [←v] at bc
  exact no_three (w b%2) (w b) (by omega) a b c ac
    (Nat.lt_of_add_lt_add_left ab) (Nat.lt_of_add_lt_add_left bc)

theorem obstruct (w : Int → Nat) (a b c d : Int)
    (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : rank w a < rank w b) (bc : rank w b < rank w c) (cd : rank w c < rank w d)
    (u : w a=w b) (v : w c=w d) (same : w b=w c ∨ w b%2 ≠ w c%2) : False := by
  rcases same with eq|ne
  · exact triple w a b c ac ab bc u eq
  · unfold rank at ab cd
    rw [u] at ab
    rw [←v] at cd
    exact opposite (w b%2) (w c%2) (w b) (w c) (by omega) (by omega) ne
      a b c d ac bd (Nat.lt_of_add_lt_add_left ab) (Nat.lt_of_add_lt_add_left cd)

#print axioms inj
#print axioms mono
#print axioms triple
#print axioms obstruct
end Erdos195.BandKey
