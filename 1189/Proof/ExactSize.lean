import ConstructCount

/-! # Interpolation on the actual matrix of pair multiplicities
The theorem works directly on the function used to build the labels.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

def vary (d : Data I P Q) (u : P → Q → ℕ) : Data I P Q := {d with t := u}

def bump (u : P → Q → ℕ) (b : Q) (A : Finset P) (p : P) (q : Q) :=
  u p q + if p ∈ A ∧ q = b then 1 else 0

theorem count_bump (d : Data I P Q) (u : P → Q → ℕ) (b : Q) (A : Finset P) :
    (d.vary (bump u b A)).count = (d.vary u).count + A.card * (d.r b - 1) := by
  have gain : (∑ p, ∑ q, (d.r q-1) * bump u b A p q) =
      (∑ p, ∑ q, (d.r q-1)*u p q) + A.card*(d.r b-1) := by
    have line (p : P) : (∑ q, (d.r q-1) * bump u b A p q) =
        (∑ q, (d.r q-1)*u p q) + (if p ∈ A then d.r b - 1 else 0) := by
      simp only [bump,mul_add,sum_add_distrib]
      by_cases h : p ∈ A <;> simp [h]
    simp_rw [line]
    rw [sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp
  have eq (u : P → Q → ℕ) : (d.vary u).count =
    d.F + (∑ i, (d.H i - d.J i)) + (∑ b, (d.q b - d.r b)) +
    (∑ a, (d.p a - d.R a)) + (∑ p, ∑ q, (d.r q-1)*u p q) + d.crossCount := rfl
  rw [eq,eq,gain]
  omega

structure Bracket (d : Data I P Q) (upper : P → Q → ℕ) (b : Q)
    (A : Finset P) (offset k : ℕ) : Prop where
  le : ∀ p q, d.t p q ≤ upper p q
  min : offset + d.count ≤ k
  max : k ≤ offset + (d.vary upper).count
  rpos : ∀ q, 2 ≤ d.r q
  steps : ∀ q, d.r q - 1 ≤ A.card
  unit : d.r b = 2

theorem tune {upper : P → Q → ℕ} {b : Q} {A : Finset P} {offset k : ℕ}
    (h : d.Bracket upper b A offset k) :
    ∃ u : P → Q → ℕ, (∀ p q, d.t p q ≤ u p q) ∧
      (∀ p q, u p q ≤ bump upper b A p q) ∧ offset + (d.vary u).count = k := by
  let reach (gap : ℕ) := ∃ u : P → Q → ℕ, (∀ p q, d.t p q ≤ u p q) ∧
    (∀ p q, u p q ≤ upper p q) ∧ offset + (d.vary u).count + gap = k
  have yes : ∃ gap, reach gap := ⟨k - (offset + d.count),d.t,fun _ _ => le_rfl,h.le,
    Nat.add_sub_of_le h.min⟩
  obtain ⟨u,lu,uu,eq⟩ := Nat.find_spec yes
  have gap : Nat.find yes ≤ A.card := by
    by_contra! bad
    have incr : ∃ p q, u p q < upper p q := by
      by_contra! none
      have e : u = upper := funext fun p => funext fun q => Nat.le_antisymm (uu p q) (none p q)
      rw [e] at eq
      have := h.max
      omega
    obtain ⟨p,q,hpq⟩ := incr
    have cost := h.steps q
    have poss : reach (Nat.find yes - (d.r q-1)) := by
      refine ⟨bump u q {p},fun i j => (lu i j).trans (Nat.le_add_right _ _),?_,?_⟩
      · intro i j
        unfold bump
        split
        · next e =>
          obtain ⟨e,rfl⟩ := e
          rw [mem_singleton.mp e]
          exact hpq
        · simpa using uu i j
      · rw [count_bump,card_singleton,one_mul]
        omega
    have := Nat.find_min' yes poss
    have pay := h.rpos q
    omega
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq gap
  refine ⟨bump u b S,fun p q => (lu p q).trans (Nat.le_add_right _ _),?_,?_⟩
  · intro p q
    apply Nat.add_le_add (uu p q)
    split
    · next cond => rw [if_pos ⟨hs cond.1,cond.2⟩]
    · exact Nat.zero_le _
  · rw [count_bump,hc,h.unit]
    omega
#print axioms tune
end E1189.Construct.Data
