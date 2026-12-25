import ForceFree

/-!
# Finite reassignment rigidity

The only coverage input is the exclusion of an uncovered point on each
surviving product. The proof exposes each prescribed pair. It uses the
nonnegative part of R + A + missing - X as a lower bound on the remaining
domain, common to all exposures, so no coupling of exposures is assumed.
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
namespace E1189.Force
open Finset
variable {ι P : Type} {α : ι → Type} {S W V : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [∀ i, Fintype (α i)]
variable {g : Grid ι P α S W V}

variable [Nontrivial ι] [∀ i, Nontrivial (α i)] [Inhabited V] [DecidableEq V]

theorem expose (h : Valid g) (p q : P) (hne : g.group p ≠ g.group q) :
    ∃ w ∈ g.missed, ∃ s : ι → S, (∀ i, s i ∈ g.sel i) ∧
      ∀ r, active g w s r → r ∈ ({p,q} : Finset P) := by
  classical
  obtain ⟨forced,_,_,only⟩ := Gates.saturation g.z _ _ (full_unique h) h.glower (two_full h)
  obtain ⟨w,hw,iff⟩ := only _ _ hne
  have fp := (iff (g.group p)).mpr (Or.inl rfl)
  have fq := (iff (g.group q)).mpr (Or.inr rfl)
  obtain ⟨x,hx,ex⟩ := (match_fiber h fp).2.1 p rfl
  obtain ⟨y,hy,ey⟩ := (match_fiber h fq).2.1 q rfl
  let s (i : ι) := if i = g.group p then x else if i = g.group q then y
    else Classical.choose (sel_nonempty h i)
  have sm (i : ι) : s i ∈ g.sel i := by
    unfold s
    split
    · next he => rwa [he]
    · split
      · next he => rwa [he]
      · exact Classical.choose_spec (sel_nonempty h i)
  refine ⟨w,hw,s,sm,?_⟩
  intro r er
  obtain ⟨a,ha,_⟩ := forced (g.group r)
  have eq := eligible_full h ha (p := r) rfl er
  have hf : full g (g.group r) (w (g.group r)) := eq.symm ▸ ha
  rcases (iff _).mp hf with hr | hr
  · have e := (atGroup (g:=g) (s:=s) (w:=w) hr).mp er
    rw [show s (g.group p) = x by simp [s]] at e
    exact mem_insert.mpr (Or.inl ((match_fiber h fp).2.2 _ _ _ hr rfl e ex))
  · have e := (atGroup (g:=g) (s:=s) (w:=w) hr).mp er
    rw [show s (g.group q) = y by simp [s, Ne.symm hne]] at e
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((match_fiber h fq).2.2 _ _ _ hr rfl e ey)))

theorem pair_bound (h : Valid g) {o : W} (ho : o ∈ g.good)
    (p q : P) (hne : g.group p ≠ g.group q) :
    residual g p o * residual g q o ≤ g.pins p q ∧ g.pins p q ≤ g.R p * g.R q := by
  obtain ⟨w,hw,s,hs,sub⟩ := expose h p q hne
  have ne : p ≠ q := fun e => hne (congrArg g.group e)
  have f := free h hw hs ho {p,q} (by simp [ne]) sub
  have cap := Gate.two_eligible f ne (blocked h hw hs ho {p,q})
  have le (r : P) : residual g r o ≤ (g.D w s o r).card :=
    Nat.sub_le_iff_le_add.mpr (h.account w hw s hs o ho r)
  have l := h.counts p q ne
  exact ⟨(Nat.mul_le_mul (le p) (le q)).trans (cap.trans l.1),l.2⟩

theorem rigidity (h : Valid g) : Rigid g := by
  obtain ⟨all,gateIff,gates,_⟩ := Gates.saturation g.z _ _ (full_unique h) h.glower (two_full h)
  have selectors (i : ι) : (g.sel i).card = (fiber g i).card := by
    obtain ⟨a,ha,_⟩ := all i
    exact (match_fiber h ha).1
  have account (p : P) (_ : p ∈ univ) (o : W) (_ : o ∈ g.good) :
      g.R p + g.A p + g.missing p ≤ residual g p o + g.X p o := by
    unfold residual
    omega
  have tested (p : P) (_ : p ∈ univ) (o : W) (ho : o ∈ g.good) :
      ∃ rt zt : ℕ, 0 < rt ∧ rt ≤ zt ∧ residual g p o * zt ≤ g.R p * rt := by
    obtain ⟨q,ne,zero⟩ := h.tester p
    have bound := pair_bound h ho p q ne
    refine ⟨g.R q,residual g q o,h.positive q,?_,bound.1.trans bound.2⟩
    unfold residual
    rw [zero o ho]
    omega
  obtain ⟨needed,deficit,⟨o,ho,e⟩,pairs⟩ := Tester.rigidity
    (fun p q => g.group p ≠ g.group q) h.sub (fun p _ => h.budget p)
    account tested (fun _ hw p _ q _ => pair_bound h hw p q) h.rare
  exact ⟨gates,selectors,all,gateIff,fun p => needed p (mem_univ p),
    fun p => deficit p (mem_univ p),⟨o,ho,fun p => e p (mem_univ p)⟩,
    fun p q => pairs p (mem_univ p) q (mem_univ q)⟩

#check rigidity
#print axioms rigidity
end E1189.Force

