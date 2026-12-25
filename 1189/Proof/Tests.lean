import Frontier
open HitFrontier

/-- Digit supports for the divisors 2, 3, 4, 6, 12. -/
def d12 : List (Digit 5) :=
  [⟨2, by decide, fun i => i.val != 1⟩,
   ⟨2, by decide, fun i => i.val == 2 || i.val == 4⟩,
   ⟨3, by decide, fun i => i.val == 1 || i.val >= 3⟩]

def no12 : List (Digit 4) :=
  [⟨2, by decide, fun i => i.val != 1⟩,
   ⟨2, by decide, fun i => i.val == 2⟩,
   ⟨3, by decide, fun i => i.val == 1 || i.val == 3⟩]

def redundant : List (Digit 6) :=
  [⟨2, by decide, fun i => i.val != 1⟩,
   ⟨2, by decide, fun i => i.val == 2 || i.val >= 4⟩,
   ⟨2, by decide, fun i => i.val == 5⟩,
   ⟨3, by decide, fun i => i.val == 1 || i.val == 3 || i.val == 4⟩]

#eval (canCover d12, check d12)
#eval (canCover no12, check no12)
#eval (canCover redundant, check redundant)
