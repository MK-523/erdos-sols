import Std

/-!
Local verification for the alternating block construction of Erdős 195.
Fix an alleged occurrence a,b,c,d. The hypotheses describe the construction
at its separating binary node. The extra hypotheses of the directional version encode the effects of
the endpoint choice and the stage of activation. Construction of the
layout and verification of the hypotheses are in Direction.md.
-/
namespace Erdos195.Directed

/-- Even blocks (starting with zero) list nonnegative entries. -/
structure Layout where
  block : Int → Nat
  bound : Nat → Nat
  side : ∀ x, (block x % 2 = 0 ↔ 0 ≤ x)
  old : ∀ x i, block x < i → x.natAbs ≤ bound i
  cover : ∀ x y i, block x < i → block y % 2 = i % 2 →
    y.natAbs ≤ 5 * x.natAbs → block y ≤ i

/-- 'first i' means the child containing a,c comes first in block i.
The fields are necessary local rules for an ordered occurrence. -/
structure AtNode (l : Layout) (a b c d : Int) where
  first : Nat → Prop
  active : Prop
  outward : Prop
  activation : Nat
  onTime : active ↔ activation ≤ l.block b
  byNext : activation ≤ l.block b + 1
  ab : l.block a = l.block b → first (l.block b)
  bc : l.block b = l.block c → ¬first (l.block b)
  cd : l.block c = l.block d → first (l.block c)
  -- An old a wins in the inward rule. In the outward rule, if c is
  -- also present the aligned endpoint is in the child of a and c.
  lone : ¬ active → l.block a < l.block b →
    (¬outward ∨ l.block b = l.block c) → first (l.block b)
  -- A missing representative of the current ray lies beyond its cutoff.
  farther : ¬active → l.block c % 2 = l.block b % 2 →
    l.block b < l.block c → b.natAbs < c.natAbs
  flip : (active ∨ outward) → first (l.block b) → ¬ first (l.block b + 1)
  same : active → ¬first (l.block b) → ¬ first (l.block b + 2)
  birth : ¬active → ¬outward → first (l.block b) → ¬ first (l.block b + 2)
  fillC : active → first (l.block b) → l.block c % 2 = l.block b % 2 →
    c.natAbs ≤ 2 * b.natAbs + l.bound (l.block b) → l.block c ≤ l.block b
  fillD : active → ¬ first (l.block b) → l.block b = l.block c →
    l.block d % 2 = l.block b % 2 →
    d.natAbs ≤ 2 * c.natAbs + l.bound (l.block b) → l.block d ≤ l.block b

theorem localization (l : Layout) (a b c d : Int)
    (h : a + c = 2*b) (g : b + d = 2*c)
    (u : l.block a ≤ l.block b) (v : l.block b ≤ l.block c)
    (w : l.block c ≤ l.block d) (n : AtNode l a b c d) :
    ¬n.active ∧ l.block b < l.block c ∧
    (n.outward ↔ ((0 ≤ b ∧ b < c) ∨ (b < 0 ∧ c < b))) := by
  have sa := l.side a
  have sb := l.side b
  have sc := l.side c
  have sd := l.side d
  have nc : l.block a = l.block b → l.block b ≠ l.block c :=
    fun e f => n.bc f (n.ab e)
  have nd : l.block b = l.block c → l.block c ≠ l.block d := by
    intro e f
    have q := n.cd f
    rw [← e] at q
    exact n.bc e q
  by_cases cp : l.block c % 2 = l.block b % 2
  · by_cases dp : l.block d % 2 = l.block b % 2
    · have lim : l.block d ≤ l.block b + 2 := by
        by_cases e : a.natAbs ≤ b.natAbs
        · exact l.cover b d _ (by omega) (by omega) (by omega)
        · exact l.cover a d _ (by omega) (by omega) (by omega)
      have z : l.block b ≠ l.block c := by
        intro e
        by_cases ac : n.active
        · have le := n.fillD ac (n.bc e) e dp (by omega)
          exact nd e (by omega)
        · exact n.bc e (n.lone ac (by have ne : l.block a ≠ l.block b := fun j => nc j e; omega) (Or.inr e))
      have eqc : l.block c = l.block b + 2 := by omega
      have fe := n.cd (by omega)
      rw [eqc] at fe
      by_cases ac : n.active
      · exfalso
        have f : n.first (l.block b) := Classical.byContradiction (fun q => n.same ac q fe)
        have mc : c.natAbs ≤ 2 * b.natAbs + l.bound (l.block b) := by
          by_cases e : l.block a = l.block b
          · omega
          · have := l.old a (l.block b) (by omega)
            omega
        exact z (Nat.le_antisymm v (n.fillC ac f cp mc))
      · have out : n.outward := by
          apply Classical.byContradiction
          intro no
          apply n.birth ac no _ fe
          rcases Nat.eq_or_lt_of_le u with e|e
          · exact n.ab e
          · exact n.lone ac e (Or.inl no)
        have mag := n.farther ac cp (by omega)
        exact ⟨ac, by omega, fun _ => by omega, fun _ => out⟩
    · exfalso
      have lm : l.block d ≤ l.block a + 1 := by
        apply l.cover a d _ (by omega) (by omega)
        omega
      have eq : l.block a = l.block b := by omega
      exact nc eq (by omega)
  · have lm : l.block d ≤ l.block a + 1 := by
      apply l.cover a d _ (by omega) (by omega)
      omega
    have e : l.block a = l.block b := by omega
    have f : l.block c = l.block b+1 := by omega
    have p := n.cd (by omega)
    rw [f] at p
    have nact : ¬(n.active ∨ n.outward) := fun ac => n.flip ac (n.ab e) p
    exact ⟨fun h => nact (Or.inl h), by omega,
      fun h => False.elim (nact (Or.inr h)), fun _ => by omega⟩

/-- Adjacent quadruples along one progression have the same separating
node, hence the same activation time. Neither can start after activation. -/
theorem no_five (l : Layout) (a b c d e : Int)
    (h : a + c = 2*b) (g : b + d = 2*c) (f : c + e = 2*d)
    (u : l.block a ≤ l.block b) (v : l.block b ≤ l.block c)
    (w : l.block c ≤ l.block d) (z : l.block d ≤ l.block e)
    (n : AtNode l a b c d) (m : AtNode l b c d e)
    (sameNode : n.activation = m.activation) : False := by
  have step := (localization l a b c d h g u v w n).2.1
  have off := (localization l b c d e g f v w z m).1
  have byNext := n.byNext
  exact off (m.onTime.mpr (by omega))

#print axioms localization
#print axioms no_five
end Erdos195.Directed
