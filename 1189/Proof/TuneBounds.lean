import ExactSize
import Necessity

/-! # All the numerical inequalities survive interpolation -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

variable {c : Params P}

theorem vary_mono {u v : P → Q → ℕ} (h : d.t ≤ u) (le : u ≤ v)
    (ord : ∀ b, ∃ p, 0 < d.t p b) (hi : (d.vary v).Bounds c) :
    (d.vary u).Bounds c := by
  have atMost (p : P) : (d.vary u).A p ≤ (d.vary v).A p :=
    sum_le_sum fun q _ => le p q
  have b := hi.concentration
  refine {
    fit := ⟨hi.fit.selector,hi.fit.medium,?_⟩
    gate := hi.gate
    groups := hi.groups
    tall := hi.tall
    balanced := hi.balanced
    concentration := ⟨b.rpos,b.hi,?_,b.mp,b.dp,b.bp,?_,?_⟩
    ordinary := ?_
    positive := hi.positive
    tester := ?_
    big := hi.big
    margin := hi.margin
    roomPos := hi.roomPos
    small := hi.small }
  · intro p
    exact (Nat.add_le_add_right (Nat.add_le_add_left (atMost p) _) _).trans (hi.fit.large p)
  · intro p q
    exact (Nat.mul_le_mul_left _ (le p q)).trans (b.width p q)
  · intro p
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (atMost p) _)).trans (b.scale p)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (sum_le_sum (fun p _ => atMost p)) _))) b.degree
  · intro q
    obtain ⟨p,hp⟩ := ord q
    exact ⟨p,hp.trans_le (h p q)⟩
  · intro p
    obtain ⟨q,hq,z⟩ := hi.tester p
    exact ⟨q,hq,fun b => Nat.eq_zero_of_le_zero ((le q b).trans (z b).le)⟩

theorem tuned {upper : P → Q → ℕ} {b : Q} {A : Finset P} {offset k : ℕ}
    (h : d.Bracket upper b A offset k)
    (ord : ∀ b, ∃ p, 0 < d.t p b) (hi : (d.vary (bump upper b A)).Bounds c) :
    ∃ u, d.t ≤ u ∧ u ≤ bump upper b A ∧
      (d.vary u).Bounds c ∧ offset + (d.vary u).count = k := by
  obtain ⟨u,lo,le,eq⟩ := tune h
  exact ⟨u,lo,le,vary_mono lo le ord hi,eq⟩

#print axioms tuned
end E1189.Construct.Data
