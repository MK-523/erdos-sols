import JointSampling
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
namespace Book
variable (b : Book I Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
variable {F : Finset (Finset ℕ)} {T : Finset ℕ}

def agrees (y : SharpMarginal.Joint a) (l : ℕ) :=
  ∀ j ∈ b.md l, (y j).2 (b.pick l j) = f l (b.coord l j)

def passed (y : SharpMarginal.Joint a) :=
  b.labels.filter (fun l => l ∈ live ∧ b.agrees a f y l)

def clear (U : ℕ) := SharpMarginal.good a (fun P : ↥b.supports => b.raw f P.val) (U:ℚ)

theorem amount {y : SharpMarginal.Joint a} {l : ℕ} (ok : b.agrees a f y l) :
    ∏ z ∈ b.medium l, (b.raw f (b.lg l)).mark l z ((split a y).2 z) = 1 := by
  refine prod_eq_one fun z hz => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact if_pos (ok j hj)

theorem capped {y : SharpMarginal.Joint a} (hy : y ∈ b.clear a f U) :
    Multiplicity (b.passed a f live y) b.lg (U^2) := by
  intro P
  let B := (b.passed a f live y).filter (fun l => b.lg l = P)
  by_cases ne : B.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have m := mem_filter.mp hi
    have mp : P ∈ b.supports :=
      mem_image.mpr ⟨i,(mem_filter.mp m.1).1,m.2⟩
    have bound := SharpMarginal.good_bound a (fun z : ↥b.supports =>
      b.raw f z.val) hy ⟨P,mp⟩
    have sub : B ⊆ (b.raw f P).labels := by
      intro l hl
      obtain ⟨hl,e⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,e⟩
    have est : ∑ _l ∈ B, (1:ℚ) ≤ (b.raw f P).X (split a y).2 := by
      unfold Test.X
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun l _ _ =>
        prod_nonneg (fun z _ => (b.raw f P).nn l z _)))
      apply sum_le_sum
      intro l hl
      obtain ⟨u,e⟩ := mem_filter.mp hl
      have pay := b.amount a f (mem_filter.mp u).2.2
      rw [e] at pay
      exact pay.symm.le
    have fin := est.trans bound
    simp only [sum_const,nsmul_eq_mul,mul_one] at fin
    exact_mod_cast fin
  · change B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

variable {b : Book I Q} (h : b.Parameters D A R x U r)
  {sel : ℕ → I} (inj : ∀ t ∈ F, Set.InjOn sel ↑t)
  {y : SharpMarginal.Joint a}
include h

theorem exists_clear : (b.clear a f U).Nonempty := by
  have xp : (1:ℚ) < x := by exact_mod_cast (show 1 < x from h.xpos)
  have u := tail a (fun z : ↥b.supports => b.raw f z.val)
    (lt_trans zero_lt_one xp) (Nat.cast_pos.mpr h.upos)
    (by rw [Fintype.card_coe];exact Nat.cast_le.mpr h.count)
    (show (x:ℚ)^6 ≤ (U:ℚ)^r by exact_mod_cast h.order)
    (N:=R^D) (D:=A) (fun z => h.toLayout.mult z.val)
    (fun z l hl => card_image_le.trans (h.arity l (mem_filter.mp
      (show l ∈ b.atRow z.val from hl)).1))
    (fun _ l _ z _ => ⟨f l z,fun _ ne => if_neg ne⟩) h.load
  have e : 0 < 1 - 1/(x:ℚ)^5 :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_lt_pow₀ xp (by decide)))
  by_contra empty
  unfold clear at empty
  rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at u
  exact e.not_ge u

omit h in
theorem trial_pass {L : Type} {u : ℚ} {Y : J → Type} [∀ j, Fintype (Y j)]
    (c : Trial J L Y F R u) (w : ∀ j, Y j) (t : Finset ℕ) (l : L) :
    l ∈ c.passed w t ↔ l ∈ (c.tests t).labels ∧ l ∈ c.live t ∧ (c.tests t).event l w = 1 :=
  mem_filter

include inj in
theorem pass_of {l : ℕ} {t : Finset ℕ} (m : l ∈ b.passed a f live y)
    (e : b.lg l = t.image sel) :
    l ∈ (experiment a f live h F sel inj).trial.passed y t := by
  obtain ⟨u,v,ok⟩ := mem_filter.mp m
  rw [trial_pass]
  refine ⟨mem_filter.mpr ⟨u,e⟩,v,?_⟩
  exact prod_eq_one fun j hj => if_pos (ok j hj)

#print axioms capped
#print axioms exists_clear
end Book
end E1189.Joint
