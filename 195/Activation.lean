import Std

/-!
Local verification for the alternating block construction of Erdős 195.
Fix an alleged occurrence a,b,c,d. The hypotheses describe the construction
at its separating binary node. Existence of the layout is proved on paper.
-/
namespace Erdos195.Activation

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
  ab : l.block a = l.block b → first (l.block b)
  bc : l.block b = l.block c → ¬first (l.block b)
  cd : l.block c = l.block d → first (l.block c)
  lone : ¬ active → l.block a < l.block b → first (l.block b)
  flip : active → first (l.block b) → ¬ first (l.block b + 1)
  same : active → ¬first (l.block b) → ¬ first (l.block b + 2)
  birth : ¬active → first (l.block b) → ¬ first (l.block b + 2)
  fillC : active → first (l.block b) → l.block c % 2 = l.block b % 2 →
    c.natAbs ≤ 2 * b.natAbs + l.bound (l.block b) → l.block c ≤ l.block b
  fillD : active → ¬ first (l.block b) → l.block b = l.block c →
    l.block d % 2 = l.block b % 2 →
    d.natAbs ≤ 2 * c.natAbs + l.bound (l.block b) → l.block d ≤ l.block b

theorem localization (l : Layout) (a b c d : Int)
    (h : a + c = 2*b) (g : b + d = 2*c)
    (u : l.block a ≤ l.block b) (v : l.block b ≤ l.block c)
    (w : l.block c ≤ l.block d) (n : AtNode l a b c d) :
    ¬n.active ∧ l.block a = l.block b ∧ l.block c = l.block b+1 ∧
    l.block d = l.block c ∧ l.block a % 2 ≠ l.block c % 2 := by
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
    · exfalso
      have lim : l.block d ≤ l.block b + 2 := by
        by_cases e : a.natAbs ≤ b.natAbs
        · exact l.cover b d _ (by omega) (by omega) (by omega)
        · exact l.cover a d _ (by omega) (by omega) (by omega)
      have z : l.block b ≠ l.block c := by
        intro e
        by_cases ac : n.active
        · have le := n.fillD ac (n.bc e) e dp (by omega)
          exact nd e (by omega)
        · exact n.bc e (n.lone ac (by have ne : l.block a ≠ l.block b := fun j => nc j e; omega))
      have eqc : l.block c = l.block b + 2 := by omega
      have fe := n.cd (by omega)
      rw [eqc] at fe
      by_cases ac : n.active
      · have f : n.first (l.block b) := Classical.byContradiction (fun q => n.same ac q fe)
        have mc : c.natAbs ≤ 2 * b.natAbs + l.bound (l.block b) := by
          by_cases e : l.block a = l.block b
          · omega
          · have := l.old a (l.block b) (by omega)
            omega
        exact z (Nat.le_antisymm v (n.fillC ac f cp mc))
      · apply n.birth ac _ fe
        rcases Nat.eq_or_lt_of_le u with e|e
        · exact n.ab e
        · exact n.lone ac e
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
    exact ⟨fun ac => n.flip ac (n.ab e) p, e, f, by omega, by omega⟩

#print axioms localization
end Erdos195.Activation
