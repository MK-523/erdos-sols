import PureSafe

/-! The semantics of finite expression trees, with every divisor checked positive. -/
namespace E1189.Pure

inductive Tree
  | input
  | sub (a b : Tree)
  | div (a b : Tree)
  | exp (a : Tree)

namespace Tree

def eval : Tree → ℕ → ℕ
  | input, k => k
  | sub a b, k => a.eval k - b.eval k
  | div a b, k => a.eval k / b.eval k
  | exp a, k => 2 ^ a.eval k

def valid : Tree → Prop
  | input => True
  | sub a b => a.valid ∧ b.valid
  | div a b => a.valid ∧ b.valid ∧ ∀ k, 0 < b.eval k
  | exp a => a.valid

theorem safe {t : Tree} (h : t.valid) : Safe t.eval := by
  induction t with
  | input => exact Safe.var
  | sub _ _ x y => exact Safe.sub (x h.1) (y h.2)
  | div _ _ x y => exact Safe.div (x h.1) (y h.2.1) h.2.2
  | exp _ x => exact Safe.exp (x h)

end Tree

theorem safe_iff_tree {f : ℕ → ℕ} : Safe f ↔ ∃ t : Tree, t.valid ∧ t.eval = f := by
  constructor
  · intro h
    induction h with
    | var => exact ⟨.input, trivial, rfl⟩
    | sub _ _ a b =>
      obtain ⟨s,hs,rfl⟩ := a
      obtain ⟨t,ht,rfl⟩ := b
      exact ⟨.sub s t, ⟨hs,ht⟩, rfl⟩
    | div _ _ pos a b =>
      obtain ⟨s,hs,rfl⟩ := a
      obtain ⟨t,ht,rfl⟩ := b
      exact ⟨.div s t, ⟨hs,ht,pos⟩, rfl⟩
    | exp _ a =>
      obtain ⟨s,hs,rfl⟩ := a
      exact ⟨.exp s, hs, rfl⟩
  rintro ⟨t,h,rfl⟩
  exact Tree.safe h

theorem Arith.tree {f : ℕ → ℕ} (h : Arith f) : ∃ t : Tree, t.valid ∧ t.eval = f :=
  safe_iff_tree.mp (Safe.of_arith h)

#print axioms Arith.tree
end E1189.Pure
