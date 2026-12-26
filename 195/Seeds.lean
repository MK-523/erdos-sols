import Std

/-! A local test. All points with index < n are listed first.
The next negative window prefers the even child, the next positive
window prefers the odd child, at each binary split of *signed* values.
The packed integer stores the rank of x in byte x. -/
namespace Seeds

def rank (t x : Nat) := (t >>> (8*x)) % 256

/-- Halve the positive step until the odd factor is reached. -/
def low (h : Nat) : Nat :=
  if h = 0 then 1 else if h % 2 = 1 then 1 else 2 * low (h/2)
termination_by h
decreasing_by omega

/-- x < y in value. Decide separately which one occurs first.
Here c is the third term and d the fourth, in traversal order. -/
def pair (n t x y : Nat) : Bool :=
  let h := y-x
  let q := low h
  let u := h/q
  let i := rank t x
  let j := rank t y
  if i == j then false
  else if i < j then
    if y+h < n then
      -- If c follows b, d must be present and precede c.
      rank t (y+h) < j || (y+2*h < n && rank t (y+2*h) < rank t (y+h))
    else
      -- c has the same q-bit as x. The right window prefers bit 1.
      x/q % 2 == 0
  else if 2*h ≤ x then
    -- Both c and d inside. Forbid every internal decreasing progression.
    rank t (x-h) < i || rank t (x-2*h) < rank t (x-h)
  else if u > 3 then true
  else if h ≤ x then rank t (x-h) < i
  else
    -- c has the same q-bit as y. The left window prefers bit 0.
    y/q % 2 == 1

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k

def good (n t : Nat) : Bool :=
  every (fun y => rank t y < n && every (fun x => pair n t x y) y) n

theorem every_iff (p : Nat → Bool) (n : Nat) :
    every p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    simp only [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hs⟩ i hi
      by_cases e : i = n
      · exact e.symm ▸ h
      · exact hs i (by omega)
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

def Valid (n t : Nat) : Prop :=
  ∀ y < n, rank t y < n ∧ ∀ x < y, pair n t x y = true

theorem sound {n t : Nat} (h : good n t = true) : Valid n t := by
  simpa only [good, every_iff, Bool.and_eq_true, decide_eq_true_eq, Valid] using h

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def t8 : Nat := 0x501070603040200
theorem valid8 : Valid 8 t8 := sound (by decide +kernel)
#print axioms valid8

def t16 : Nat := 0x80205030a01090f0d0b0e0c06070400
theorem valid16 : Valid 16 t16 := sound (by decide +kernel)
#print axioms valid16

def t32 : Nat := 0x14060b0211040c0316080a0115071c1f191b171d1a10181e1205130f0d0e0900
theorem valid32 : Valid 32 t32 := sound (by decide +kernel)
#print axioms valid32

def t64 : Nat := 0x32101906230b15022d0e17042109160333121b08240d140134111a07360c393f313b353e223a373c29272c3d282a382b2e0f18052f0a1e30251f26201c1d1300
theorem valid64 : Valid 64 t64 := sound (by decide +kernel)
#print axioms valid64

def t128 : Nat := 0x6f3353125d1e41076728490c57173e036b2d4d0f591a3f045f20450a55153c016e2f50145b1c43096425470e56163d027c3554135e1f420868294a0d7734787f7332527d5c1d74796526487b7030517e6a2c4c11662776067231713975197a3a6d2e4e105a1b40056021460b6c2b4f3b692a4b38581863246223443761223600
theorem valid128 : Valid 128 t128 := sound (by decide +kernel)
#print axioms valid128

end Seeds
