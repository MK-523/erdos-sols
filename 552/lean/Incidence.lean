import Init

namespace E552.Gap

universe u

/-- Field operations and the laws needed below, with characteristic two
    expressed by the fact that each additive inverse is the element itself. -/
class CharTwoField (K : Type u) extends Add K, Mul K, Inv K, Zero K, OfNat K 1 where
  zero_ne_one : (0 : K) ≠ 1
  zero_add : ∀ a : K, 0 + a = a
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_self : ∀ a : K, a + a = 0
  zero_mul : ∀ a : K, 0 * a = 0
  one_mul : ∀ a : K, 1 * a = a
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1

namespace Incidence
open CharTwoField
variable {K : Type u} [CharTwoField K]

def R (p q : K × K) : Prop := p.1 * q.2 + p.2 * q.1 = 1

theorem irrefl (p : K × K) : ¬ R p p := by
  unfold R
  rw [mul_comm p.2 p.1, add_self]
  exact zero_ne_one

theorem symm {p q : K × K} (h : R p q) : R q p := by
  unfold R at *
  rw [mul_comm q.1 p.2, mul_comm q.2 p.1, add_comm]
  exact h

private theorem undo_add (a b : K) : a + (a + b) = b := by
  rw [← add_assoc, add_self, zero_add]

private theorem cancel_mul {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) :
    b = c := by
  have t := congrArg (fun x : K => a⁻¹ * x) h
  change a⁻¹ * (a * b) = a⁻¹ * (a * c) at t
  rw [← mul_assoc, ← mul_assoc, mul_comm a⁻¹ a, mul_inv a ha, one_mul, one_mul] at t
  exact t

def rowX (x y v : K) : K := y⁻¹ * (x * v + 1)

theorem row_hit (x y v : K) (hy : y ≠ 0) : R (x,y) (rowX x y v,v) := by
  change x * v + y * (y⁻¹ * (x * v + 1)) = 1
  rw [← mul_assoc, mul_inv y hy, one_mul, undo_add]

/-- In each row with second coordinate v there is exactly one neighbor. -/
theorem unique_u (x y v : K) (hy : y ≠ 0) :
    ∃ u : K, R (x,y) (u,v) ∧ ∀ w : K, R (x,y) (w,v) → w = u := by
  refine ⟨rowX x y v, row_hit x y v hy, ?_⟩
  intro w hw
  have h := hw.trans (row_hit x y v hy).symm
  change x * v + y * w = x * v + y * rowX x y v at h
  have t := congrArg (fun z : K => x * v + z) h
  change x * v + (x * v + y * w) = x * v + (x * v + y * rowX x y v) at t
  rw [undo_add, undo_add] at t
  exact cancel_mul hy t

private theorem pair_cancel (a b c : K) : (a + b) + (a + c) = b + c := by
  rw [add_assoc, ← add_assoc b, add_comm b a, add_assoc a b c, undo_add]

private theorem eliminate {a b c d u v : K}
    (h₁ : a * v + b * u = 1) (h₂ : c * v + d * u = 1) :
    (a * d + c * b) * u = a + c := by
  have h : a * (c * v + d * u) + c * (a * v + b * u) = a + c := by
    rw [h₁, h₂, mul_comm a 1, mul_comm c 1, one_mul, one_mul]
  rw [mul_add, mul_add, ← mul_assoc a c, ← mul_assoc c a,
      mul_comm c a, pair_cancel, ← mul_assoc a d, ← mul_assoc c b] at h
  rw [mul_comm _ u, mul_add, mul_comm u (a * d), mul_comm u (c * b)]
  exact h

private theorem eq_of_sum_zero {a b : K} (h : a + b = 0) : a = b := by
  have t := undo_add a b
  rw [h, add_comm, zero_add] at t
  exact t

private theorem coordinates {p q z : K × K} (hp : R p z) (hq : R q z) :
    (p.1 * q.2 + q.1 * p.2) * z.1 = p.1 + q.1 ∧
    (p.1 * q.2 + q.1 * p.2) * z.2 = p.2 + q.2 := by
  unfold R at hp hq
  refine ⟨eliminate hp hq, ?_⟩
  rw [add_comm] at hp hq
  have t := eliminate hp hq
  rw [mul_comm p.2 q.1, mul_comm q.2 p.1, add_comm (q.1 * p.2)] at t
  exact t

theorem common_unique {p q z w : K × K} (hne : p ≠ q)
    (hpz : R p z) (hqz : R q z) (hpw : R p w) (hqw : R q w) : z = w := by
  obtain ⟨hx, hy⟩ := coordinates hpz hqz
  obtain ⟨hx', hy'⟩ := coordinates hpw hqw
  have hd : p.1 * q.2 + q.1 * p.2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hx hy
    exact hne (Prod.ext (eq_of_sum_zero hx.symm) (eq_of_sum_zero hy.symm))
  exact Prod.ext (cancel_mul hd (hx.trans hx'.symm)) (cancel_mul hd (hy.trans hy'.symm))

/-- Full rows indexed by D and any desired first coordinates E on row one. -/
abbrev Vertex (D E : K → Prop) :=
  {p : K × K // D p.2 ∨ (p.2 = 1 ∧ E p.1)}

def Adj {D E : K → Prop} (p q : Vertex D E) : Prop :=
  R p.val q.val

/-- The stronger common-neighbor formulation of four-cycle-freeness. -/
def C4Free {V : Type u} (A : V → V → Prop) : Prop :=
  ∀ p q z w : V, p ≠ q → A p z → A q z → A p w → A q w → z = w

/-- Each vertex has an injection from the selected rows into its neighbors,
    so in the finite case its degree is at least the number of full rows. -/
theorem row_witness (D E : K → Prop) (hne : ∀ v : K, D v → v ≠ 0) :
    (∀ p : Vertex D E, ¬ Adj p p) ∧
    (∀ p q : Vertex D E, Adj p q → Adj q p) ∧
    C4Free (Adj (D := D) (E := E)) ∧
    (∀ p : Vertex D E, ∃ f : {v : K // D v} → Vertex D E,
      Function.Injective f ∧ ∀ v, Adj p (f v) ∧ (f v).val.2 = v.val) := by
  refine ⟨fun p => irrefl p.val, fun _ _ h => symm h, ?_, ?_⟩
  · intro p q z w hpq hpz hqz hpw hqw
    have h : p.val ≠ q.val := fun e => hpq (Subtype.ext e)
    exact Subtype.ext (common_unique h hpz hqz hpw hqw)
  · intro p
    have hy : p.val.2 ≠ 0 := by
      rcases p.property with hd | ⟨h, _⟩
      · exact hne _ hd
      · rw [h]
        exact Ne.symm zero_ne_one
    let f : {v : K // D v} → Vertex D E :=
      fun v => ⟨(rowX p.val.1 p.val.2 v.val, v.val), Or.inl v.property⟩
    refine ⟨f, ?_, fun v => ⟨row_hit p.val.1 p.val.2 v.val hy, rfl⟩⟩
    intro v w h
    exact Subtype.ext (congrArg (fun z : Vertex D E => z.val.2) h)

end Incidence
end E552.Gap
