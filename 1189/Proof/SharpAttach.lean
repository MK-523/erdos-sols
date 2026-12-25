import SharpGate
import Coordinates
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

open Chain
variable {Q L I V J A : Type} [Fintype Q] [DecidableEq Q] {W : Q → Type} [∀ q, Fintype (W q)]
  [DecidableEq I] [Fintype I] [Fintype V] [Fintype J] [Fintype A]
variable {N : ℕ → ℕ} {w : ℕ → ℚ} {x : ℚ} {B : Finset ℕ} {lengths : J → ℕ}
variable {axes : A → Finset J} {use : A → Prop} {f : A → Points lengths}

namespace Gate
variable (g : V → Gate Q L I W N w M R D σ x)

/-- All residual values of the current large-prime variables can be lifted
to actual coordinate points. A hit there comes from a surviving label
on that fibre. This is a pointwise test, without a cover assumption. -/
def Lifts (axes : A → Finset J) (use : A → Prop) (f : A → Points lengths) : Prop :=
  ∀ v s ω (h : ω ∈ ((g v).examine s).good),
    let r := (g v).space s ω h
    ∀ z : ∀ i, Fin (r.widths i), ∃ y : Points lengths,
      ∀ l, use l → (∀ j ∈ axes l, y j = f l j) →
        ∃ e ∈ r.labels, ∀ i ∈ r.supp e, (z i).val = r.value e i

theorem lifts_cover (lift : Lifts g axes use f)
    (h : ∀ y : Points lengths, ∃ l, use l ∧ ∀ j ∈ axes l, y j = f l j) :
    ∀ v, (g v).CoversAll := by
  intro v s ω hω z
  obtain ⟨y,hy⟩ := lift v s ω hω z
  obtain ⟨l,hl,hn⟩ := h y
  exact hy l hl hn

/-- Three observable defects in a reassignment. Strict supply loss, a
single or ordinary trigger lost at a singleton test, or a cross/medium
deficit at an allowed pattern. -/
def Defect : Prop :=
  (∑ v, (g v).spent < ∑ v, (g v).need) ∨
  (∃ v, (g v).supports = ∅ ∧ ∃ p,
    R < (g v).free (g v).top p + (g v).extra (g v).top p) ∨
  (∃ v, (g v).active ∈ (g v).supports ∧
    (∃ (α : ℕ → ℚ) (B : ℚ), (∀ j, 0 ≤ α j) ∧ (∑ j ∈ (g v).active, α j) ≤ 1 ∧
      (∀ S ∈ (g v).supports, 1-B ≤ ∑ j ∈ S, α j) ∧ B < α (g v).top) ∧
    ∃ s : ∀ j, Fin (N j), volume (fun j => (g v).free j (s j)) (g v).active ≤ x ∧
      ∃ l ∈ (((g v).examine s).tests (g v).active).labels,
        ((g v).examine s).Missing (g v).active l)

theorem obstruction (cfg : Settings M R D σ b (1/x^5)) (hx : 2 ≤ x)
    (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j)
    (budget : ∑ v, (g v).spent ≤ ∑ v, (g v).need)
    (lift : Lifts g axes use f) (loss : Defect g) :
    ¬∀ y : Points lengths, ∃ l, use l ∧ ∀ j ∈ axes l, y j = f l j := by
  intro cover
  have all := lifts_cover g lift cover
  obtain ⟨eq,pivot,_⟩ := forced g cfg np wp all budget
  rcases loss with less|⟨v,empty,p,gt⟩|⟨v,test,⟨α,B,nn,up,low,big⟩,s,size,l,mem,bad⟩
  · exact less.ne (sum_congr rfl fun v _ => eq v)
  · obtain ⟨num,en⟩ := pivot v p
    rw [num,add_comm,en] at gt
    exact (lt_irrefl _ gt)
  · exact all_labels g cfg np wp all budget v test α nn up B low big s hx size l mem bad

end Gate

/-- A finite witness that one particular reassignment cannot cover.
The data need only describe one gate family. -/
structure Audit (axes : A → Finset J) (use : A → Prop) (f : A → Points lengths) where
  V : Type
  Q : Type
  L : Type
  I : Type
  W : Q → Type
  [vs : Fintype V]
  [qs : Fintype Q]
  [is' : Fintype I]
  [ws : ∀ q, Fintype (W q)]
  [dq : DecidableEq Q]
  [di : DecidableEq I]
  N : ℕ → ℕ
  w : ℕ → ℚ
  x : ℚ
  σ : ℚ
  b : ℚ
  M : ℕ
  R : ℕ
  D : ℕ
  g : V → Gate Q L I W N w M R D σ x
  cfg : Settings M R D σ b (1/x^5)
  hx : 2 ≤ x
  np : ∀ j, 0 < N j
  wp : ∀ j, 0 < w j
  budget : ∑ v, (g v).spent ≤ ∑ v, (g v).need
  lift : Gate.Lifts g axes use f
  loss : Gate.Defect g

theorem Audit.reject (a : Audit axes use f) :
    ¬∀ y : Points lengths, ∃ l, use l ∧ ∀ j ∈ axes l, y j = f l j := by
  let := a.vs
  let := a.qs
  let := a.is'
  let := a.ws
  let := a.dq
  let := a.di
  exact Gate.obstruction a.g a.cfg a.hx a.np a.wp a.budget a.lift a.loss

/-- Reduction to a recipe for the intended assignment and local tests after
deletions. The option on the left is an immediately uncovered point. -/
structure CoordinateData (lengths : J → ℕ) (axes : A → Finset J) : Prop where
  pos : ∀ j, 0 < lengths j
  cop : ∀ i j, i ≠ j → (lengths i).Coprime (lengths j)
  fwd : ∃ f : A → Points lengths, ∀ y : Points lengths, ∃ l, ∀ j ∈ axes l, y j = f l j
  challenge : ∀ (use : A → Prop) (f : A → Points lengths), (∃ l, ¬use l) →
    (∃ y : Points lengths, ∀ l, use l → ¬∀ j ∈ axes l, y j = f l j) ∨
      Nonempty (Audit axes use f)

theorem CoordinateData.force (a : CoordinateData lengths axes) :
    Realized (Moduli lengths axes) ∧ Essential (Moduli lengths axes) := by
  apply transfer lengths a.cop axes a.pos a.fwd
  intro use f h l
  by_contra hl
  rcases a.challenge use f ⟨l,hl⟩ with ⟨y,hy⟩ | test
  · obtain ⟨u,ok,hit⟩ := h y
    exact hy u ok hit
  · exact test.elim fun t => t.reject h

theorem finish_integer {D₁ W₁ : ℕ} {mult : A → ℕ} {k X : ℕ}
    (a : CoordinateData lengths axes) (base : Base D₁ B)
    (pl : Plan D₁ W₁ mult (Moduli lengths axes))
    (sz : B.card + Fintype.card A = k) (hb : ∀ m ∈ B, m ≤ X)
    (ho : ∀ i, mult i * Moduli lengths axes i ≤ X) :
    Irred (join B mult (Moduli lengths axes)) ∧
    (join B mult (Moduli lengths axes)).card = k ∧ leastModulus k ≤ X :=
  ⟨pl.irreducible base a.force.1 a.force.2, (pl.size base).trans sz,
    pl.min_le base a.force.1 a.force.2 sz hb ho⟩

#print axioms Gate.obstruction
#print axioms finish_integer
end E1189.Sharp
