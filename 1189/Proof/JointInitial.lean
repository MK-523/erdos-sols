import JointExtraLayer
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
variable {b : Book I Q} (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
  {Y : I → Type} (allowed : ∀ i, Finset (Y i)) (val : ℕ → ∀ i, Y i)

theorem reject_empty (c : b.Residual a f live allowed val) (h : b.Parameters D A R x U r)
    {lo : I → ℕ} {m : ℕ} (hr : Room I D U m lo)
    (broad : ∀ i, lo i ≤ (allowed i).card) : False := by
  obtain ⟨y,hy⟩ := exists_clear a f h
  have cov : ∀ p : ∀ i, Fin (allowed i).card, ∃ l ∈ b.passed a f live y,
      ∀ i ∈ b.lg l, (p i).val = encode (allowed i) (val l i) := by
    intro p
    obtain ⟨l,hl,u,pass,hit⟩ := b.residual_finite a f live allowed val c hy p
    exact ⟨l,mem_filter.mpr ⟨hl,u,pass⟩,hit⟩
  obtain ⟨e,he,empty,_⟩ := SharpAvoid.gridOfMultiplicity (W:=fun i => Fin (allowed i).card)
    (b.passed a f live y) b.lg (fun e i v => v.val = encode (allowed i) (val e i)) ∅
    (fun i _ => ⟨⟨0,(hr.size i).trans_le (broad i)⟩⟩)
    (fun _ _ _ _ _ _ ha hb => Fin.ext (ha.trans hb.symm)) hr.degree
    (fun e he => h.degree e (mem_filter.mp he).1) (b.capped a f live hy)
    (by simpa only [Fintype.card_fin] using hr.fit (w:=fun i => (allowed i).card) ∅ (by simp) (fun i _ => broad i)) cov (fun _ h => (notMem_empty _ h).elim)
  obtain ⟨i,hi⟩ := h.nonempty e (mem_filter.mp he).1
  exact notMem_empty _ (empty hi)

#print axioms reject_empty
end Book
end E1189.Joint
