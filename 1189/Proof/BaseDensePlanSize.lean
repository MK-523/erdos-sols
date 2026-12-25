import BaseDensePlan

/-! # Schedule-independent cost of every fixed row -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring
open Construct.Data.WideBase
variable (v : Wiring m)

def origin : Extra.Point (fun i => Fin (v.gate i)) :=
  fun i => ⟨0,(v.all_prime (.inl i)).pos⟩

def extras (F : Finset (Finset ℕ)) :=
  Fintype.card (Extra.Stock (N s b) (origin v) F (b^s.τ))

def fixed (F : Finset (Finset ℕ)) :=
  (∏ i, (v.gate i-1)) +
  (∑ i : Fin (count s), (v.H (.inl i) - N s b i.val)) +
  (∑ j : J m, (v.H (.inr j) - Fintype.card (Q m j))) +
  (∑ i : I s b, (p s b i - b^s.τ)) +
  (∑ i : Sigma (Q m), (q m i - 1)) +
  v.extras F

def overhead (F : Finset (Finset ℕ)) :=
  Chain.Digits.count (expo (b^s.d)) (ns v.E (b^s.d)) + v.fixed F

theorem size {B : Book (I s b) (Q m)}
    (h : s.At b x) (hb : Numeric.threshold s (K₀ s) ≤ b)
    (z : B.Frame (N s b) s.D)
    (full : z.G = range (count s))
    (std : ∀ w j (hj : j < count s), z.sel w j = ⟨⟨j,hj⟩,w j⟩)
    (part : ∀ j i, ∃ l ∈ B.labels, j ∈ B.md l ∧ B.pick l j = i) :
    Fintype.card (v.plan h hb z full std part).Label = v.fixed z.sets + B.labels.card := by
  let u := v.plan h hb z full std part
  have ls (i : Fin (count s)) : Fintype.card (u.LS i) = v.H (.inl i) - N s b i.val := by
    rw [Fintype.card_fin]
    exact congrArg (· - N s b i.val) (v.selector_size (.inl i))
  have ms (j : J m) : Fintype.card (u.MS j) = v.H (.inr j) - Fintype.card (Q m j) := by
    rw [Fintype.card_fin]
    exact congrArg (· - Fintype.card (Q m j)) (v.selector_size (.inr j))
  have bg (i : I s b) : Fintype.card (u.big i).Label = p s b i - b^s.τ := reel_size _
  have md (i : Sigma (Q m)) : Fintype.card (u.mid i).Label = q m i - 1 := reel_size _
  have gt : Fintype.card u.Gates = ∏ i, (v.gate i-1) := Fintype.card_fin _
  have ex : Fintype.card u.Extras = v.extras z.sets := rfl
  change Fintype.card u.Label = _
  unfold Plan.Label
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_sum,Fintype.card_sum,gt,ex,Fintype.card_coe]
  simp only [Fintype.card_sigma,ls,ms,bg,md,fixed,Nat.add_assoc]

#print axioms size
end Wiring
end E1189.Dense.Concrete
