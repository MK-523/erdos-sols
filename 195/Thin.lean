import Std

/-! A finite set with a sparse boundary for x ↦ 3x + e, |e| ≤ 2M.
The series hypothesis is expressed through integer partial sums. -/
namespace Erdos195.Thin
set_option maxHeartbeats 3000000

def Mono (F : Nat → Nat) := ∀ i j, i ≤ j → F i ≤ F j
def budget (F : Nat → Nat) (k q j : Nat) := F (3^(k+j)) / q

def spent (F : Nat → Nat) (k q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 3*spent F k q j + (budget F k q (j+1) - budget F k q j)

def Divergence (F : Nat → Nat) : Prop :=
  ∀ k q A : Nat, 0 < q → ∃ J, A * 3^J < spent F k q J

def low (M k j : Nat) := 2*3^(k+j)+M

def Fits (F : Nat → Nat) (k q A j x : Nat) :=
  x + spent F k q j ≤ A*3^j

def region (F : Nat → Nat) (M k q A J x : Nat) :=
  x ≤ low M k 0 ∨ ∃ j, j ≤ J ∧ low M k j ≤ x ∧ Fits F k q A j (x+M)

def Slot (F : Nat → Nat) (k q A M x z : Nat) :=
  ∃ j, budget F k q j < z ∧ z ≤ budget F k q (j+1) ∧
    x+M+spent F k q j+z = A*3^j+budget F k q j+1

theorem power {i j : Nat} (le : i ≤ j) : (3:Nat)^i ≤ 3^j :=
  Nat.pow_le_pow_right (by decide) le

theorem increasing {F : Nat → Nat} (m : Mono F) (k q : Nat) {i j : Nat} (le : i ≤ j) :
    budget F k q i ≤ budget F k q j :=
  Nat.div_le_div_right (m _ _ (power (by omega)))

theorem unique {F : Nat → Nat} {k q A M x y z : Nat} (m : Mono F)
    (h : Slot F k q A M x z) (a : Slot F k q A M y z) : x=y := by
  obtain ⟨i,lo,hi,v⟩ := h
  obtain ⟨j,l,r,w⟩ := a
  have eq : i=j := by
    by_cases e : i<j
    · have := increasing m k q (i:=i+1) (j:=j) e
      omega
    by_cases f : j<i
    · have := increasing m k q (i:=j+1) (j:=i) f
      omega
    omega
  subst j
  omega

theorem escape {F : Nat → Nat} (mono : Mono F) (M k q A J x y : Nat)
    (init : 3*low M k 0+3*M ≤ A) (last : A*3^J < spent F k q J)
    (px : region F M k q A J x) (py : ¬region F M k q A J y)
    (a : 3*x ≤ y+2*M) (b : y ≤ 3*x+2*M) :
    ∃ z, 0 < z ∧ z ≤ F y / q ∧ Slot F k q A M x z := by
  have yl : low M k 0 < y := Nat.lt_of_not_ge (fun e => py (.inl e))
  rcases px with u|⟨j,jJ,lx,v⟩
  · apply False.elim
    refine py (.inr ⟨0,by omega,by omega,?_⟩)
    simp only [Fits,spent,Nat.pow_zero,Nat.mul_one]
    omega
  unfold Fits at v
  have lt : j < J := by
    by_cases e : j=J
    · subst j; omega
    · omega
  have ly : low M k (j+1) ≤ y := by
    unfold low at *
    rw [← Nat.add_assoc,Nat.pow_succ]
    omega
  have miss : ¬Fits F k q A (j+1) (y+M) := fun p => py (.inr ⟨j+1,lt,ly,p⟩)
  unfold Fits at miss
  rw [spent, Nat.pow_succ, ← Nat.mul_assoc] at miss
  let z := budget F k q j + (A*3^j - (x+M+spent F k q j)) + 1
  have monoB := increasing mono k q (i:=j) (j:=j+1) (by omega)
  have maxB : budget F k q (j+1) ≤ F y / q :=
    Nat.div_le_div_right (mono _ _ (by unfold low at ly; omega))
  refine ⟨z,?_,?_,j,?_,?_,?_⟩ <;> unfold z <;> omega

structure Block (F : Nat → Nat) (M R q : Nat) where
  holds : Nat → Prop
  bound : Nat
  contains : ∀ x, x ≤ R → holds x
  finite : ∀ x, holds x → x ≤ bound
  code : Nat → Nat → Prop
  unique : ∀ x y z, code x z → code y z → x=y
  charge : ∀ x y, holds x → ¬holds y → 3*x ≤ y+2*M → y ≤ 3*x+2*M →
    ∃ z, 0 < z ∧ z ≤ F y / q ∧ code x z

theorem blocks {F : Nat → Nat} (mono : Mono F) (div : Divergence F)
    (M R q : Nat) (pos : 0 < q) : Nonempty (Block F M R q) := by
  have g : ∀ i : Nat, i ≤ 3^i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have p : 0 < (3:Nat)^i := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  let A := 3*low M R 0+3*M
  obtain ⟨J,last⟩ := div R q A pos
  refine ⟨⟨region F M R q A J, low M R 0 + A*3^J,?_,?_,
    Slot F R q A M, fun _ _ _ => unique mono,
    fun x y => escape mono M R q A J x y (Nat.le_refl _) last⟩⟩
  · intro x hx
    left
    have := g R
    simp only [low, Nat.add_zero]
    omega
  · rintro x (h|⟨j,l,_,h⟩)
    · omega
    · have := Nat.mul_le_mul_left A (power l)
      unfold Fits at h
      omega

#print axioms blocks
end Erdos195.Thin
