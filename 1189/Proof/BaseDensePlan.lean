import BaseDensePlanWiring

/-! # Constructing a Plan with the required numerical certificates -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring
variable (v : Wiring m)

theorem selector_size (i : Fin (count s) ⊕ J m) :
    Fintype.card (∀ d, Fin (v.axis i d)) = v.H i := by
  rw [Fintype.card_pi,Aux.Coordinates.H]
  simp only [Fintype.card_fin]

variable {B : Book (I s b) (Q m)} (h : s.At b x)
  (hb : Numeric.threshold s (K₀ s) ≤ b)
  (z : B.Frame (N s b) s.D)
  (full : z.G = range (count s))
  (std : ∀ w j (hj : j < count s), z.sel w j = ⟨⟨j,hj⟩,w j⟩)
  (part : ∀ j i, ∃ l ∈ B.labels, j ∈ B.md l ∧ B.pick l j = i)

def plan : Plan z (Aux.digits s.r s.c) (b^s.τ) where
  g := v.gate
  h i := v.axis (.inl i)
  k j := v.axis (.inr j)
  p := p s b
  q := q m
  ag i := (v.all_prime (.inl i)).two_le
  ah i d := (v.all_prime (.inr (.inl i,d))).one_lt
  ak j d := (v.all_prime (.inr (.inr j,d))).one_lt
  ap i := (band_prime (p_mem i)).one_lt
  aq i := (band_prime (q_mem m i)).one_lt
  large i := by
    rw [selector_size]
    exact (group_large h i).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (v.selector_lower _))
  medium j := by
    rw [selector_size]
    exact (group_medium m h j).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (v.selector_lower _))
  qp := Data.qp m
  a i := reelQuota s (p s b i)
  u i := reelQuota s (q m i)
  big i := bigReel h (p_lo h i)
  mid i := mediumReel s (band_prime (q_mem m i)).two_le
  enough := Concrete.enough m hb
  full := full
  std := std
  part := part

theorem points : Fintype.card (Extra.Point (fun i => Fin (v.gate i))) = v.G := by
  rw [Fintype.card_pi,Aux.Coordinates.G]
  simp only [Fintype.card_fin]

theorem wide (i : I s b) :
    let u := v.plan h hb z full std part
    3*(Numeric.lo s (p s b i)+Fintype.card (Extra.Point u.G)*(b^s.τ)) ≤
      3*b^s.τ+u.a i := by
  intro u
  apply Numeric.wide h hb (p_lo h i) _ le_rfl
  exact Nat.mul_le_mul_right _ (v.points.le.trans v.gate_bound)

include h hb full in
theorem room : Book.Room (I s b) s.D (b^s.β) z.G.card (fun i => Numeric.lo s (p s b i)) :=
  Numeric.room h hb (by rw [full,card_range];exact count_le s)
    _ (p_inj s h.base) (p_room h)

include h hb full in
theorem limits : Book.Frame.Limits z x (b^s.τ) :=
  Numeric.limits h hb z (by rw [full,card_range];exact count_le s)

include h hb in
theorem parameters {A : ℕ} (ha : A ≤ 2*s.r+1)
    (layout : B.Layout s.D A (b^s.τ) x) (count : B.supports.card ≤ x) :
    B.Parameters s.D A (b^s.τ) x (b^s.β) (Numeric.power s) := by
  apply Numeric.parameters h hb ha _ layout count
  rw [Fintype.card_coe]
  exact m.count

#print axioms plan
#print axioms wide
#print axioms room
#print axioms parameters
end Wiring
end E1189.Dense.Concrete
