import BaseDensePlanCost
import JointPlanAxis

/-! # All outside axes are distinct prime coordinates -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}

namespace Wiring
variable (v : Wiring m) {B : Book (I s b) (Q m)}
    (h : s.At b x) (hb : Numeric.threshold s (K₀ s) ≤ b)
    (z : B.Frame (N s b) s.D)
    (full : z.G = range (count s))
    (std : ∀ w j (hj : j < count s), z.sel w j = ⟨⟨j,hj⟩,w j⟩)
    (part : ∀ j i, ∃ l ∈ B.labels, j ∈ B.md l ∧ B.pick l j = i)
local notation "ρ" => (v.plan h hb z full std part)

abbrev Index (s : Scale t) (m : Partition s b x) :=
  Aux.Index s.r s.c (Fin (count s)) (Fin (count s) ⊕ J m)

def classify : (ρ).Coord → Index s m ⊕ I s b ⊕ Sigma (Q m)
  | .inl i => .inl (.inl i)
  | .inr (.inl (i,d)) => .inl (.inr (.inl i,d))
  | .inr (.inr (.inl (j,d))) => .inl (.inr (.inr j,d))
  | .inr (.inr (.inr (.inl p))) => .inr (.inl p)
  | .inr (.inr (.inr (.inr q))) => .inr (.inr q)

def restore : Index s m ⊕ I s b ⊕ Sigma (Q m) → (ρ).Coord
  | .inl (.inl i) => (ρ).cg i
  | .inl (.inr (.inl i,d)) => (ρ).cl i d
  | .inl (.inr (.inr j,d)) => (ρ).cm j d
  | .inr (.inl p) => (ρ).cp p
  | .inr (.inr q) => (ρ).cq q

def val : Index s m ⊕ I s b ⊕ Sigma (Q m) → ℕ
  | .inl i => v.prime i
  | .inr (.inl i) => p s b i
  | .inr (.inr i) => q m i

theorem val_eq (j : (ρ).Coord) : (ρ).lengths j = val v (classify v h hb z full std part j) := by
  rcases j with i|⟨i,d⟩|⟨i,d⟩|i|i <;> rfl

theorem data_bounds (h : s.At b x) :
    (∀ i : Index s m, v.prime i ≤ b^s.d) ∧
    (∀ i : I s b, b^s.c < p s b i) ∧
    (∀ i : Sigma (Q m), b^s.d < q m i ∧ q m i ≤ b^s.c) := by
  have := s.bounds
  exact ⟨fun i => (v.most _ (v.mem_E i)).trans (Nat.le_self_pow (by omega) _),
    fun i => (mem_Ioc.mp (mem_filter.mp (p_range h.base i)).1).1,
    fun i => mem_Ioc.mp (mem_filter.mp (q_mem m i)).1⟩

include h in
theorem val_inj : Function.Injective (val v) := by
  obtain ⟨ea,ep,eq⟩ := data_bounds v h
  have bound : b^s.d ≤ b^s.c := Nat.pow_le_pow_right h.pos (by have := s.bounds;omega)
  rintro (a|p'|q') (z|u|y) he <;> simp only [val] at he
  · rw [v.prime.injective he]
  · exact ((ep u).not_ge (he ▸ (ea a).trans bound)).elim
  · exact ((eq y).1.not_ge (he ▸ ea a)).elim
  · exact ((ep p').not_ge (he.symm ▸ (ea z).trans bound)).elim
  · rw [p_inj s h.base he]
  · exact ((ep p').not_ge (he.symm ▸ (eq y).2)).elim
  · exact ((eq q').1.not_ge (he.symm ▸ ea z)).elim
  · exact ((ep u).not_ge (he ▸ (eq q').2)).elim
  · rw [q_inj m he]

theorem prime (j : (ρ).Coord) : ((ρ).lengths j).Prime := by
  rw [val_eq]
  rcases classify v h hb z full std part j with i|i|i
  · exact v.all_prime i
  · exact band_prime (p_mem i)
  · exact band_prime (q_mem m i)

theorem injective : Function.Injective (ρ).lengths := by
  have left : Function.LeftInverse (restore v h hb z full std part)
      (classify v h hb z full std part) := by
    rintro (i|⟨i,d⟩|⟨i,d⟩|i|i) <;> rfl
  intro i j eq
  rw [val_eq,val_eq] at eq
  exact left.injective (val_inj v h eq)

theorem cop : ∀ i j : (ρ).Coord, i ≠ j → ((ρ).lengths i).Coprime ((ρ).lengths j) :=
  fun i j ne => (Nat.coprime_primes (prime v h hb z full std part i)
    (prime v h hb z full std part j)).mpr ((injective v h hb z full std part).ne ne)

theorem apart : ∀ n ∈ Construct.Data.WideBase.ns v.E (b^s.d), ∀ i : (ρ).Coord,
    Nat.Coprime n ((ρ).lengths i) := by
  intro n hn i
  apply BaseDense.digit_coprime hn (prime v h hb z full std part i)
  rw [val_eq]
  rcases classify v h hb z full std part i with a|p'|q'
  · exact Or.inr (v.mem_E a)
  · have bound : b^s.d ≤ b^s.c := Nat.pow_le_pow_right h.pos (by have := s.bounds;omega)
    exact Or.inl (bound.trans_lt ((data_bounds v h).2.1 p'))
  · exact Or.inl ((data_bounds v h).2.2 q').1

#print axioms prime
#print axioms cop
#print axioms apart
end Wiring
end E1189.Dense.Concrete
