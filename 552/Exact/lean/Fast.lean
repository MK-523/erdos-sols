import Base

namespace E552

def mask : List Nat → Nat
  | [] => 0
  | x :: xs => (2^x) ||| mask xs

def fresh : List Nat → Bool
  | [] => true
  | x :: xs => !(mask xs).testBit x && fresh xs

def unionBits (B : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => B x ||| unionBits B xs

/-- Two different neighbors of i can share only i. -/
def clear (B : Nat → Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    let z := B x &&& unionBits B xs
    ((z == 0) || (z == 2^i)) && clear B i xs

def examine (N n : Nat) (B : Nat → Nat) (i : Nat) (row : List Nat) : Bool :=
  decide (N ≤ row.length + n) &&
  fresh row &&
  (mask row == B i) &&
  row.all (fun j => decide (j < N) && (j != i) && ((B j &&& 2^i) == 2^i)) &&
  clear B i row

def scan (P : Nat → List Nat → Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, x :: xs => P i x && scan P (i+1) xs


theorem mem_mask {a : Nat} {l : List Nat} :
    (mask l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := x)]

theorem fresh_sound {l : List Nat} (h : fresh l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true] at h
    apply List.nodup_cons.mpr
    refine ⟨fun hx => ?_, ih h.2⟩
    have e := mem_mask.mpr hx
    simp [e] at h

theorem scan_sound {P : Nat → List Nat → Bool} {i : Nat} {L : List (List Nat)}
    (h : scan P i L = true) (x : Nat) (hx : x < L.length) : P (i+x) L[x] = true := by
  induction L generalizing x i with
  | nil => simp at hx
  | cons a l ih =>
    simp only [scan, Bool.and_eq_true] at h
    cases x with
    | zero => exact h.1
    | succ k =>
      have h' := ih h.2 k (by simpa using hx)
      rw [show i+1+k = i+k.succ by omega] at h'
      exact h'

theorem union_mem {B : Nat → Nat} {x y : Nat} {l : List Nat} (h : x ∈ l)
    (p : (B x).testBit y = true) : (unionBits B l).testBit y = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with e|m
    · exact .inl (e ▸ p)
    · exact .inr (ih m)

theorem clear_sound {B : Nat → Nat} {x y z i : Nat} {l : List Nat} (h : clear B i l = true)
    (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y)
    (a : (B x).testBit z = true) (b : (B y).testBit z = true) : i = z := by
  induction l with
  | nil => simp at hx
  | cons t ts ih =>
    simp only [clear, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have head (p : (B t).testBit z = true) (q : (unionBits B ts).testBit z = true) : i = z := by
      have eq : (B t &&& unionBits B ts).testBit z = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨p,q⟩
      rcases h.1 with e|e
      · simp [e] at eq
      · simpa only [e, Nat.testBit_two_pow, decide_eq_true_eq] using eq
    rcases List.mem_cons.mp hx with ex|mx <;> rcases List.mem_cons.mp hy with ey|my
    · exact False.elim (ne (ex.trans ey.symm))
    · exact head (ex ▸ a) (union_mem my b)
    · exact head (ey ▸ b) (union_mem mx a)
    · exact ih h.2 mx my

theorem certify {N n : Nat} (L : List (List Nat)) (B : Nat → Nat)
    (sz : L.length = N)
    (check : scan (examine N n B) 0 L = true) : ExistsAvoid N n := by
  let G : Rows := fun i => L.getD i []
  have good : ∀ x, x < N → examine N n B x (G x) = true := by
    intro x hx
    have h : x < L.length := by omega
    have e := scan_sound check x h
    simpa only [Nat.zero_add,G,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
      Option.getD_some] using e
  simp only [examine, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at good
  have code (x : Nat) (hx : x < N) : mask (G x) = B x := (good x hx).1.1.2
  have bd (x : Nat) (hx : x < N) (y : Nat) (hy : y ∈ G x) : y < N :=
    ((good x hx).1.2 y hy).1.1
  have sym (x : Nat) (hx : x < N) (y : Nat) (hy : y ∈ G x) : x ∈ G y := by
    have e := ((good x hx).1.2 y hy).2
    have a := congrArg (fun z : Nat => z.testBit x) e
    rw [← mem_mask, code y (bd x hx y hy)]
    simpa [Nat.testBit_and] using a
  refine ⟨G, ⟨⟨?_, bd, ?_, sym⟩, ?_, ?_⟩⟩
  · intro x hx
    exact fresh_sound (good x hx).1.1.1.2
  · intro x hx he
    exact ((good x hx).1.2 x he).1.2 rfl
  · intro x hx y hy ne a ha ha' b hb hb'
    have left : (B x).testBit b = true := by rw [← code x hx]; exact mem_mask.mpr hb
    have right : (B y).testBit b = true := by rw [← code y hy]; exact mem_mask.mpr hb'
    exact clear_sound (good a (bd x hx a ha)).2 (sym x hx a ha) (sym y hy a ha') ne left right
  · intro x hx
    exact (good x hx).1.1.1.1

end E552

