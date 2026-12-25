import ForceLocal

/-!
# Forcing two full groups
Use the forbidden-pair extension bound whenever the set of all eligible
primes is contained in a prescribed set of size at most two.
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
namespace E1189.Force
open Finset
variable {ι P : Type} {α : ι → Type} {S W V : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [∀ i, Fintype (α i)]
variable {g : Grid ι P α S W V}

variable [Inhabited V] [DecidableEq V]
variable {w : ∀ i, α i} {s : ι → S} {o : W}

theorem free (h : Valid g) (hw : w ∈ g.missed) (hs : ∀ i, s i ∈ g.sel i)
    (ho : o ∈ g.good) (F : Finset P) (few : F.card ≤ 2)
    (sub : ∀ p, active g w s p → p ∈ F) :
    Gate.FreeData (g.D w s o) g.B (univ \ F) F g.R g.d := by
  refine ⟨disjoint_left.mpr (fun _ hp => (mem_sdiff.mp hp).2), ?_, fun i _ => h.dpos i, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact h.symm i (mem_univ _) j (mem_univ _) hij
  · intro p _ q _ ne
    exact (h.counts p q ne).1.trans (h.counts p q ne).2
  · intro p hp
    exact h.space w hw s hs o ho p (fun ep => (mem_sdiff.mp hp).2 (sub p ep)) F few
  · intro p _
    apply le_trans _ (h.small p)
    apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (by decide) (Nat.cast_nonneg _))
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro q _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem blocked (h : Valid g) (hw : w ∈ g.missed) (hs : ∀ i, s i ∈ g.sel i)
    (ho : o ∈ g.good) (F : Finset P) :
    ¬ ∃ f, Gate.Avoids (g.D w s o) g.B ((univ \ F) ∪ F) f := by
  rw [sdiff_union_of_subset (subset_univ _)]
  exact h.cover w hw s hs o ho

theorem good_nonempty (h : Valid g) : g.good.Nonempty := by
  have one : g.Ω.card - g.good.card < g.Ω.card :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h.rare
  exact card_pos.mp (by omega)

theorem some_active (h : Valid g) (hw : w ∈ g.missed) (hs : ∀ i, s i ∈ g.sel i) :
    ∃ p, active g w s p := by
  by_contra no
  obtain ⟨o,ho⟩ := good_nonempty h
  have f := free h hw hs ho ∅ (by simp) (fun p ep => (no ⟨p,ep⟩).elim)
  have e := Gate.no_eligible f
  rw [sdiff_empty] at e
  exact h.cover w hw s hs o ho e

theorem another (h : Valid g) (hw : w ∈ g.missed) (hs : ∀ i, s i ∈ g.sel i)
    (p : P) : ∃ q, active g w s q ∧ q ≠ p := by
  by_contra no
  have sub : ∀ q, active g w s q → q ∈ ({p} : Finset P) := by
    intro q eq'
    exact mem_singleton.mpr (Classical.byContradiction fun hn => no ⟨q,eq',hn⟩)
  have need (o : W) (ho : o ∈ g.good) : g.A p + g.R p ≤ g.X p o := by
    have f := free h hw hs ho {p} (by simp) sub
    have zero := Gate.one_eligible f (blocked h hw hs ho {p})
    have a := h.account w hw s hs o ho p
    omega
  have rare : (g.Ω.card - g.good.card) * (g.A p + 1) < g.Ω.card := by
    apply lt_of_le_of_lt _ h.rare
    apply Nat.mul_le_mul_left
    rw [Nat.add_comm 1]
    exact Nat.add_le_add_right (single_le_sum (f := g.A) (fun _ _ => Nat.zero_le _) (mem_univ p)) _
  exact (h.positive p).ne' (Tester.no_missing h.sub (h.budget p) rare need)

theorem two_full (h : Valid g) (w : ∀ i, α i) (hw : w ∈ g.missed) :
    Gates.two (full g) w := by
  obtain ⟨s,hs,only⟩ := select h w
  obtain ⟨p,hp⟩ := some_active h hw hs
  obtain ⟨q,hq,ne⟩ := another h hw hs p
  refine ⟨g.group p, g.group q, ?_, only p hp, only q hq⟩
  intro he
  exact ne ((match_fiber h (only p hp)).2.2 _ q p he.symm rfl
    ((atGroup he.symm).mp hq) hp)

#print axioms two_full
end E1189.Force

