import Std

namespace Linear475

/-- The maximum number of labels in a zero-set controls the number
of other labels it can contain, by adjoining the unused cycles. -/
theorem twoCycles (H qi qj rest ti tj extras : Nat)
    (decomposition : H = qi + qj + rest)
    (first : 0 < ti) (last : 0 < tj)
    (between : qi + qj ≤ extras) :
    H < rest + ti + tj + extras := by omega

theorem oneCycle (H q rest len : Nat) (decomposition : H = q + rest)
    (maximal : rest + len ≤ H) : len ≤ q := by omega

def bad : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then 0 else 1) + bad xs

def Five (l : List Bool) : Prop :=
  ∃ a b : List Bool, l = a ++ [true, true, true, true, true] ++ b

theorem five_cons (x : Bool) {xs : List Bool} (h : Five xs) : Five (x :: xs) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨x :: a,b,rfl⟩

theorem no_five (xs : List Bool) (h : ¬ Five xs) :
    xs.length ≤ 5 * bad xs + 4 := by
  match xs with
  | [] | [true] | [true,true] | [true,true,true] | [true,true,true,true] =>
    simp [bad]
  | false :: ys =>
    have ih := no_five ys (fun t => h (five_cons false t))
    simp [bad]
    omega
  | true :: false :: ys =>
    have ih := no_five ys (fun t => h (five_cons true (five_cons false t)))
    simp [bad]
    omega
  | true :: true :: false :: ys =>
    have ih := no_five ys (fun t => h (five_cons true (five_cons true (five_cons false t))))
    simp [bad]
    omega
  | true :: true :: true :: false :: ys =>
    have ih := no_five ys (fun t => h (five_cons true (five_cons true
      (five_cons true (five_cons false t)))))
    simp [bad]
    omega
  | true :: true :: true :: true :: false :: ys =>
    have ih := no_five ys (fun t => h (five_cons true (five_cons true
      (five_cons true (five_cons true (five_cons false t))))))
    simp [bad]
    omega
  | true :: true :: true :: true :: true :: ys =>
    exact (h ⟨[],ys,rfl⟩).elim

theorem window (xs : List Bool) (q : Nat) (hq : 2 ≤ q)
    (len : xs.length = 199*q)
    (bound : bad xs ≤ 4*(8*q)+2*(3*q+1)) : Five xs := by
  apply Classical.byContradiction
  intro h
  have := no_five xs h
  omega

theorem counts (q N : Nat) (hq : 2 ≤ q) (enough : 7*q + 1 ≤ N) :
    2*q < 8*q ∧ 2*(q+1) < (8*q-2)/2 ∧ 2*(q+1) < (N+1)/2 := by omega

def fits (W z : Int) := 0 ≤ z ∧ z ≤ W

theorem trough (W a p b x : Int) (_ha : 0 < a) (_small : 2*a < W)
    (_hb : 0 < b) (_distinct : a ≠ b)
    (_width : b+x ≤ W) (_left : W-a < p) (_down : p-b < a)
    (_right : W-a < p-b+x) (_endpt : fits W (p-b+x)) :
    fits W (p-a) ∧ fits W (p-a+x) ∧ fits W (p-a+x-b) ∧ fits W (p+x-b) ∧
    (p-a+x ≠ p-a+x-b) ∧ (p-a+x ≠ p+x-b) ∧ (p-a+x-b ≠ p+x-b) ∧
    p-a+x-b+a = p-b+x := by
  unfold fits at *
  omega

end Linear475

#print axioms Linear475.twoCycles
#print axioms Linear475.oneCycle
#print axioms Linear475.window
#print axioms Linear475.counts
#print axioms Linear475.trough

