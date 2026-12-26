import Std

namespace Short475

def K (q : Nat) := 2*q-2
def F (q : Nat) := 5*q-1

theorem pool (q : Nat) (_hq : 2 ≤ q) :
    K q + (3*q+1) = F q ∧ 2*q-3 < K q ∧ 4*q ≤ F q := by
  unfold K F
  omega

theorem secondTurn (q d N : Nat) (_hq : 2 ≤ q)
    (_hd : 1 ≤ d) (_hd' : d < q) (_hn : 4*q+1 ≤ N+d) :
    2*(q-d)-1 < (N+1)/2 := by omega

theorem center (q bad runs good left right : Nat)
    (_hq : 2 ≤ q) (_hb : bad ≤ K q + F q) (_hr : runs ≤ bad + 1)
    (_hg : good ≤ runs + left + right) (_hl : left ≤ K q) (_ht : right ≤ K q) :
    4*q + (good+bad) + F q < 27*q := by
  unfold K F at *
  omega

theorem crossing (W a b x p w : Int) (_ha : 0 < a) (_hw : a ≤ w)
    (_big : w ≤ W-a) (_left : W-a < p) (_lo : p-b < a)
    (_end : W-a < p-b+x) (_inBand : p-b+x ≤ W)
    (_width : b+x ≤ W) (_b : 0 < b) (_distinct : b ≠ w) :
    0 ≤ p-w ∧ p-w ≤ W ∧
    0 < p-w+x ∧ p-w+x < W ∧
    0 < p-w+x-b ∧ p-w+x-b ≤ W ∧
    p-w+x ≠ p-w+x-b ∧ p-w+x ≠ p-b+x ∧ p-w+x-b ≠ p-b+x ∧
    p-w+x-b+w = p-b+x := by omega

end Short475

#print axioms Short475.pool
#print axioms Short475.secondTurn
#print axioms Short475.center
#print axioms Short475.crossing

