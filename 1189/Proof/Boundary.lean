import Extension

/-!
# Consequences of the forbidden-pair extension criterion

Here U is the set of noneligible coordinates and F the eligible ones.
The alphabets have already been restricted by every class other than
the cross-group pair classes. If every possible assignment is blocked,
the fixed coordinates alone must account for the obstruction.
-/
namespace E1189.Gate
open Finset
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Inhabited W]

structure FreeData (D : V → Finset W) (B : V → V → Finset (W × W))
    (U F : Finset V) (r d : V → ℕ) : Prop where
  disjoint : Disjoint U F
  symm : SymmetricOn B (U ∪ F)
  positive : ∀ i ∈ U, 0 < d i
  pairs : ∀ i ∈ U, ∀ j ∈ U ∪ F, i ≠ j → (B i j).card ≤ r i * r j
  space : ∀ i ∈ U, d i + r i * (∑ j ∈ F, r j) ≤ (D i).card
  small : ∀ i ∈ U, 4 * (r i : ℚ) * (∑ j ∈ U, (r j : ℚ) / d j) ≤ d i

variable {D : V → Finset W} {B : V → V → Finset (W × W)}
variable {U F : Finset V} {r d : V → ℕ} {p q : V}

theorem FreeData.obstruction (h : FreeData D B U F r d)
    (covered : ¬ ∃ g, Avoids D B (U ∪ F) g) :
    ¬ ∃ g, Avoids D B F g := by
  rintro ⟨g,hg⟩
  obtain ⟨f,hf,_⟩ := product_extension D B h.disjoint h.symm hg r d h.positive h.pairs h.space h.small
  exact covered ⟨f,hf⟩

theorem no_eligible (h : FreeData D B U ∅ r d) :
    ∃ g, Avoids D B U g := by
  by_contra hn
  exact h.obstruction (by simpa using hn) ⟨fun _ => default, by simp [Avoids]⟩

theorem one_eligible (h : FreeData D B U {p} r d)
    (covered : ¬ ∃ g, Avoids D B (U ∪ {p}) g) : (D p).card = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact h.obstruction covered ⟨fun _ => x, by simp [Avoids,hx]⟩

theorem two_eligible (h : FreeData D B U {p,q} r d) (ne : p ≠ q)
    (covered : ¬ ∃ g, Avoids D B (U ∪ {p,q}) g) :
    (D p).card * (D q).card ≤ (B p q).card := by
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  change x ∈ D p at hx
  change y ∈ D q at hy
  by_contra bad
  apply h.obstruction covered
  let g := fun j => if j = p then x else y
  have hp : g p = x := if_pos rfl
  have hq : g q = y := if_neg (Ne.symm ne)
  have rev : (y,x) ∉ B q p := fun he => bad (h.symm q (by simp) p (by simp) (Ne.symm ne) _ _ he)
  exact ⟨g, by simp [Avoids,hp,hq,hx,hy,bad,rev,ne,Ne.symm ne]⟩

theorem with_tester (h : FreeData D B U {p,q} r d) (ne : p ≠ q)
    (covered : ¬ ∃ g, Avoids D B (U ∪ {p,q}) g)
    (bd : (B p q).card ≤ r p * r q) (test : r q ≤ (D q).card)
    (pos : 0 < r q) : (D p).card ≤ r p := by
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left _ test).trans ((two_eligible h ne covered).trans bd)

#print axioms no_eligible
#print axioms one_eligible
#print axioms two_eligible
#print axioms with_tester
end E1189.Gate
