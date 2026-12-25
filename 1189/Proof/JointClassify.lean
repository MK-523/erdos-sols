import JointInitial
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}


namespace Extra
open SharpSlots
variable {m : ℕ} {N : ℕ → ℕ} {P H : Fin m → Type}
  [∀ i, Fintype (P i)] [∀ i, Fintype (H i)]
variable (L : ∀ i, Block (H i) (Fin (N i.val)) (P i) R)
  (E : Point P → ∀ i q, Finset ((L i).W q))
  (B : Finset (Point P))
  (b : Book (Prime m N) Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
  (val : ℕ → ∀ q : Prime m N, (L q.1).W q.2)

def Covered :=
  ∀ (s : ∀ i, H i) (g : Point P), g ∉ B → b.Residual a f live
    (fun q => (L q.1).values (s q.1) (g q.1) q.2 (E g q.1 q.2)) val

variable {b : Book (Prime m N) Q} {lo : Prime m N → ℕ}
  (z : b.Frame N D) (h : b.Parameters D A R x U r) (hr : Book.Room (Prime m N) D U z.G.card lo)
  (many : ∀ i, 2 ≤ Fintype.card (P i))
  (size : B.card ≤ ∏ i, (Fintype.card (P i) - 1))
  (wide : ∀ g i p, 3*(lo ⟨i,p⟩+(E g i p).card) ≤ 3*R+(L i).a p)
  (cov : Covered L E B b a f live val)

include h hr many size wide cov in
theorem orientation :
    ∃ (o : Point P) (d : ∀ i, H i ≃ Fin (N i.val)),
      (∀ i s g q, ((L i).rows q).eligible ((L i).pattern (s,g)) ↔
        g = o i ∧ d i s = q) ∧
      (∀ g, g ∈ B ↔ ∀ i, g i ≠ o i) ∧ B.card = ∏ i, (Fintype.card (P i) - 1) := by
  apply SharpSlots.classification (fun i => (L i).localData) many B size
  intro s g _ none
  by_contra out
  apply Book.reject_empty a f live _ val (cov s g out) h hr
  rintro ⟨i,q⟩
  have t := ((L i).rows q).inactive (s:=(L i).pattern (s i,g i)) (E g i q)
    (fun yes => none i ⟨q,yes⟩)
  have w := wide g i q
  change lo ⟨i,q⟩ ≤ (((L i).rows q).free ((L i).pattern (s i,g i)) (E g i q)).card
  omega

#print axioms orientation
end Extra
end E1189.Joint
