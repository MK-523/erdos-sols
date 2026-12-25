import FixedStraight
import PureAnd
import PureSyntax
import Values

/-! # The exact formula for the least maximum modulus
The compact expression and its straight-line expansion agree definitionally.
One tree, independent of k, also suffices over the three-operation basis. -/
namespace E1189
open E1189.Pure

theorem exact_tree :
    ∃ t : Tree, t.valid ∧ t.eval = straight ∧
      ∀ k n : ℕ, IsLeast (Largest k) n ↔ 5 ≤ k ∧ n = t.eval k := by
  obtain ⟨t,ht,he⟩ := arithmetic.tree
  exact ⟨t,ht,he.trans straight_eq.symm,by rw [he]; exact all_sizes⟩

theorem problem1189_minimum (k : ℕ) (hk : 5 ≤ k) :
    let m := straight k
    (∃ S : Finset ℕ, S.card = k ∧ S.sup id = m ∧
      (∀ d ∈ S, 1 < d) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ U : Finset ℕ, U ⊂ S → ∀ a : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ U, ¬ x ≡ a d [ZMOD (d : ℤ)])) ∧
    (∀ S : Finset ℕ, Irred S → S.card = k → m ≤ S.sup id) := by
  have h := (straight_spec k (straight k)).mpr ⟨hk,rfl⟩
  obtain ⟨S,hs,hc,hm⟩ := h.1
  refine ⟨⟨S,hc,hm,hs.1,hs.2.1,?_⟩,fun T ht ht' => h.2 ⟨T,ht,ht',rfl⟩⟩
  intro U hu a
  by_contra! bad
  exact hs.2.2 U hu ⟨a,bad⟩

theorem first_ten :
    straight 5 = 12 ∧
    straight 6 = 24 ∧
    straight 7 = 36 ∧
    straight 8 = 36 ∧
    straight 9 = 30 ∧
    straight 10 = 30 ∧
    straight 11 = 36 ∧
    straight 12 = 36 ∧
    straight 13 = 36 ∧
    straight 14 = 36 := by
  rw [straight_eq]
  exact ⟨(explicit_eq 5 (by decide)).trans m5,
    (explicit_eq 6 (by decide)).trans m6,
    (explicit_eq 7 (by decide)).trans m7,
    (explicit_eq 8 (by decide)).trans m8,
    (explicit_eq 9 (by decide)).trans m9,
    (explicit_eq 10 (by decide)).trans m10,
    (explicit_eq 11 (by decide)).trans m11,
    (explicit_eq 12 (by decide)).trans m12,
    (explicit_eq 13 (by decide)).trans m13,
    (explicit_eq 14 (by decide)).trans m14⟩

#print axioms exact_tree
#print axioms straight_spec
#print axioms problem1189_minimum
#print axioms first_ten
end E1189
