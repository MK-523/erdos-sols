import CollisionCount

/-! A suffix above two thirds and the ten possible adjacent charges.
The proofs only assume strictly increasing positive terms bounded by n. -/
namespace Credit357
set_option maxHeartbeats 1600000

variable {S : ℕ → ℕ} {m n i j k l p : ℕ}

/-- A singleton or a suffix with sum strictly above two thirds of n. -/
def Eligible (S : ℕ → ℕ) (n l p : ℕ) : Prop :=
  2*n < 3*(S l-S p) ∨ p+1=l

/-- Moving a nonempty block of unchanged length to the right increases its sum. -/
lemma later_block (g : Increasing S m n) (ij : i < j) (kp : 0 < k)
    (bound : j+k ≤ m) : S (i+k) - S i < S (j+k) - S j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact g.inc i j ij bound
    have r := ih (by omega) (by omega)
    have v := g.inc (i+k) (j+k) (by omega) (by omega)
    have a := g.pos (i+k) (by omega)
    have b := g.pos (j+k) (by omega)
    have c := rise g (i:=i) (j:=i+k) (by omega) (by omega)
    have d := rise g (i:=j) (j:=j+k) (by omega) (by omega)
    change S (i+k+1) - S i < S (j+k+1) - S j
    omega

lemma high_two_thirds (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p)
    (long : p+1 < l) : 2*n < 3*(S l-S p) := by
  have a := w.left
  have e := w.outside
  have x := g.inc (p-1) p (by omega) (by omega)
  have y := g.inc (p-1) (p+1) (by omega) (by omega)
  rw [Nat.sub_add_cancel a] at x y
  have z := rise g (i:=p+1+1) (j:=l) (by omega) b
  omega

lemma second_two_thirds (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p)
    (long : p+5 ≤ l) : 2*n < 3*(S l-S (p+1)) := by
  have a := w.left
  have e := w.outside
  have x := later_block g (i:=p-1) (j:=p+1) (k:=2) (by omega) (by omega) (by omega)
  have y := later_block g (i:=p-1) (j:=p+3) (k:=2) (by omega) (by omega) (by omega)
  rw [show p-1+2=p+1 by omega] at x y
  rw [show p+1+2=p+3 by omega] at x
  have z := rise g (i:=p+3+2) (j:=l) (by omega) b
  omega

lemma pick_eligible (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p) :
    Eligible S n l p := by
  have e := w.right
  exact or_iff_not_imp_right.mpr (fun h => high_two_thirds g b w (by omega))

/-- Sum over the first k offsets, from 0 through k-1. -/
def reserveRow (S : ℕ → ℕ) (n z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, l => over S n z l + reserveRow S n z k (l-1)

/-- For each z = 1,2,3,4, sum the indicators at offsets 0 through z-1. -/
def reserve (S : ℕ → ℕ) (n l : ℕ) : ℕ :=
  reserveRow S n 1 1 l + reserveRow S n 2 2 l +
  reserveRow S n 3 3 l + reserveRow S n 4 4 l

lemma reserveRow_bound (S : ℕ → ℕ) (n z k l : ℕ) :
    reserveRow S n z k l ≤ k := by
  induction k generalizing l with
  | zero => simp [reserveRow]
  | succ k ih =>
    have h := ih (l-1)
    rw [reserveRow]
    unfold over
    split <;> omega

lemma reserve_bound (S : ℕ → ℕ) (n l : ℕ) : reserve S n l ≤ 10 := by
  unfold reserve
  have := reserveRow_bound S n 1 1 l
  have := reserveRow_bound S n 2 2 l
  have := reserveRow_bound S n 3 3 l
  have := reserveRow_bound S n 4 4 l
  omega

lemma reserveRow_mono (g : Increasing S m n) (b : l ≤ m) (z k : ℕ) :
    reserveRow S n z k (l-1) ≤ reserveRow S n z k l := by
  induction k generalizing l with
  | zero => simp [reserveRow]
  | succ k ih =>
    rw [reserveRow, reserveRow]
    exact Nat.add_le_add (prior g z b) (ih (l:=l-1) (by omega))

lemma reserve_mono (g : Increasing S m n) (b : l ≤ m) :
    reserve S n (l-1) ≤ reserve S n l := by
  unfold reserve
  have := reserveRow_mono g b 1 1
  have := reserveRow_mono g b 2 2
  have := reserveRow_mono g b 3 3
  have := reserveRow_mono g b 4 4
  omega

/-- Only the two ends of a row remain after a one-place shift. -/
lemma reserveRow_delta (S : ℕ → ℕ) (n z k l : ℕ) :
    reserveRow S n z k l + over S n z (l-k) =
      reserveRow S n z k (l-1) + over S n z l := by
  induction k generalizing l with
  | zero => simp [reserveRow]
  | succ k ih =>
    rw [reserveRow, reserveRow, show l-(k+1)=l-1-k by omega]
    have := ih (l-1)
    omega

lemma reserve_adjacent (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p)
    (small : l ≤ p+4) (ip : i < p) (same : S p - S i = S l - S p) :
    reserve S n (l-1) < reserve S n l := by
  obtain ⟨a,c,d,e⟩ := w
  have len : l-p < p-i := by
    by_contra! no
    have u := later_block g ip (k:=p-i) (by omega) (by omega)
    rw [show i+(p-i)=p by omega] at u
    have v := rise g (i:=p+(p-i)) (j:=l) (by omega) b
    omega
  let z := l-p
  have short : 1 ≤ z ∧ z ≤ 4 := by unfold z; omega
  have rise0 := rise g (i:=i) (j:=p-z-1) (by unfold z; omega) (by omega)
  have old : over S n z (l-z) = 0 := by
    rw [show l-z=p by unfold z; omega]
    unfold over
    rw [if_neg (by omega)]
  have fresh : over S n z l = 1 := by
    unfold over
    rw [show l-z-1=p-1 by unfold z; omega, if_pos (by unfold z; omega)]
  have change := reserveRow_delta S n z z l
  rw [old, fresh] at change
  have m1 := reserveRow_mono g b 1 1
  have m2 := reserveRow_mono g b 2 2
  have m3 := reserveRow_mono g b 3 3
  have m4 := reserveRow_mono g b 4 4
  unfold reserve
  have cases : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases cases with h|h|h|h <;> rw [h] at change <;> omega

#print axioms high_two_thirds
#print axioms second_two_thirds
#print axioms reserve_bound
#print axioms reserve_mono
#print axioms reserve_adjacent
end Credit357
