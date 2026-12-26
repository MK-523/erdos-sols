import Family

namespace E552.Gap
namespace Quadratic
open CharTwoField

/-- The two-element field, using XOR and AND. -/
@[instance_reducible] def base : CharTwoField Bool where
  add := Bool.xor
  mul := Bool.and
  inv := id
  zero := false
  ofNat := true
  zero_ne_one := by decide
  zero_add := by intro a; cases a <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_self := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_add := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv := by intro a h; cases a; exact False.elim (h rfl); rfl

variable {K : Type} [CharTwoField K]

/-- An element outside the image of the Artin-Schreier map. -/
def Omitted (a : K) : Prop := ∀ x : K, x * x + x ≠ a

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

theorem mul_zero (x : K) : x * 0 = 0 := by rw [mul_comm, zero_mul]
theorem mul_one (x : K) : x * 1 = x := by rw [mul_comm, one_mul]
theorem add_zero (x : K) : x + 0 = x := by rw [add_comm, zero_add]
theorem add_mul (x y z : K) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

/-- A pair (x,y) denotes x + yθ, where θ² = θ + a. -/
def plus (p q : K × K) : K × K := (p.1 + q.1, p.2 + q.2)
def times (a : K) (p q : K × K) : K × K :=
  (p.1 * q.1 + a * (p.2 * q.2), p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

theorem times_comm (a : K) (p q : K × K) : times a p q = times a q p := by
  apply Prod.ext <;> simp only [times] <;> ac_rfl

theorem times_assoc (a : K) (p q r : K × K) :
    times a (times a p q) r = times a p (times a q r) := by
  apply Prod.ext <;> simp only [times, mul_add, add_mul] <;> ac_rfl

theorem times_add (a : K) (p q r : K × K) :
    times a p (plus q r) = plus (times a p q) (times a p r) := by
  apply Prod.ext <;> simp only [plus, times, mul_add] <;> ac_rfl

def norm (a : K) (p : K × K) : K :=
  p.1 * p.1 + p.1 * p.2 + a * (p.2 * p.2)

def conjugate (p : K × K) : K × K := (p.1 + p.2, p.2)

theorem times_conjugate (a : K) (p : K × K) :
    times a p (conjugate p) = (norm a p, 0) := by
  apply Prod.ext
  · simp only [times, conjugate, norm, mul_add]
  · simp only [times, conjugate, mul_add]
    calc
      _ = (p.1 * p.2 + p.1 * p.2) + (p.2 * p.2 + p.2 * p.2) := by ac_rfl
      _ = 0 := by rw [add_self, add_self, zero_add]

theorem norm_nonzero {a : K} (ha : Omitted a) (p : K × K) (hp : p ≠ (0,0)) :
    norm a p ≠ 0 := by
  obtain ⟨x,y⟩ := p
  intro h
  change x * x + x * y + a * (y * y) = 0 at h
  by_cases hy : y = 0
  · subst y
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    have hx : x ≠ 0 := fun ex => hp (Prod.ext ex rfl)
    apply hx
    calc
      x = x * (x * x⁻¹) := by rw [mul_inv x hx, mul_one]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  · apply ha (x * y⁻¹)
    have ht : x * y⁻¹ * (x * y⁻¹) + x * y⁻¹ + a = 0 := by
      calc
        _ = x * y⁻¹ * (x * y⁻¹) + x * y⁻¹ * (y * y⁻¹) +
            a * (y * y⁻¹) * (y * y⁻¹) := by rw [mul_inv y hy, mul_one, mul_one, mul_one]
        _ = (x * x + x * y + a * (y * y)) * (y⁻¹ * y⁻¹) := by
          rw [add_mul, add_mul]
          ac_rfl
        _ = 0 := by rw [h, zero_mul]
    have hh := congrArg (fun z : K => z + a) ht
    change (x * y⁻¹ * (x * y⁻¹) + x * y⁻¹ + a) + a = 0 + a at hh
    rw [add_assoc _ a a, add_self, add_zero, zero_add] at hh
    exact hh

def inverse (a : K) (p : K × K) : K × K :=
  times a (conjugate p) ((norm a p)⁻¹, 0)

theorem times_inverse {a : K} (ha : Omitted a) (p : K × K) (hp : p ≠ (0,0)) :
    times a p (inverse a p) = (1,0) := by
  unfold inverse
  rw [← times_assoc, times_conjugate]
  simp only [times, mul_inv _ (norm_nonzero ha p hp), mul_zero, zero_mul, add_zero]

/-- Adjoin a root of T² + T + a. The norm computation gives inverses. -/
@[instance_reducible] def extend {a : K} (ha : Omitted a) : CharTwoField (K × K) where
  add := plus
  mul := times a
  inv := inverse a
  zero := (0,0)
  ofNat := (1,0)
  zero_ne_one := fun e => zero_ne_one (congrArg Prod.fst e)
  zero_add := by
    intro p
    change plus (0,0) p = p
    simp only [plus, zero_add]
  add_assoc := by
    intro p q r
    change plus (plus p q) r = plus p (plus q r)
    simp only [plus, add_assoc]
  add_comm := by
    intro p q
    change plus p q = plus q p
    simp only [plus, add_comm]
  add_self := by
    intro p
    change plus p p = (0,0)
    simp only [plus, add_self]
  zero_mul := by
    intro p
    change times a (0,0) p = (0,0)
    simp only [times, zero_mul, mul_zero, zero_add]
  one_mul := by
    intro p
    change times a (1,0) p = p
    simp only [times, one_mul, zero_mul, mul_zero, add_zero]
  mul_comm := times_comm a
  mul_assoc := times_assoc a
  mul_add := times_add a
  mul_inv := times_inverse ha

/-- In x²+x, the coefficient of θ is y²+y. Thus aθ is omitted. -/
theorem next_omitted {a : K} (ha : Omitted a) :
    @Omitted (K × K) (extend ha) (0,a) := by
  intro p h
  have e := congrArg Prod.snd h
  change (p.1 * p.2 + p.2 * p.1 + p.2 * p.2) + p.2 = a at e
  rw [mul_comm p.2 p.1, add_self, zero_add] at e
  exact ha p.2 e

theorem base_omitted : @Omitted Bool base true := by
  intro x
  cases x <;> decide

def base_elems : Elements Bool 2 where
  elems := [false, true]
  count := rfl
  nd := by decide
  all := by intro t; cases t <;> simp

def square_elems {L : Type} {q : Nat} (E : Elements L q) : Elements (L × L) (q * q) where
  elems := grid E.elems E.elems
  count := by rw [grid_length, E.count]
  nd := grid_nodup _ _ E.nd E.nd
  all := fun p => (in_grid _ _ _).mpr ⟨E.all p.1, E.all p.2⟩

theorem with_omitted (r : Nat) :
    ∃ (L : Type) (F : CharTwoField L), Nonempty (Elements L (2^(2^r))) ∧
      ∃ a : L, @Omitted L F a := by
  induction r with
  | zero => exact ⟨Bool, base, ⟨base_elems⟩, true, base_omitted⟩
  | succ r ih =>
    obtain ⟨L, F, ⟨E⟩, a, ha⟩ := ih
    rw [Nat.pow_succ 2 r, Nat.pow_mul, Nat.pow_two]
    exact ⟨L × L, extend ha, ⟨square_elems E⟩, (0,a), next_omitted ha⟩

end Quadratic

theorem tower (r : Nat) : ∃ (K : Type) (_ : CharTwoField K),
    Nonempty (Elements K (2^(2^r))) := by
  obtain ⟨K, F, E, _⟩ := Quadratic.with_omitted r
  exact ⟨K, F, E⟩

end E552.Gap
