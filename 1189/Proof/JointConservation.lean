import JointGate
import JointExtraGate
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
variable {N : ℕ → ℕ} {m : ℕ} {lo : I → ℕ}
namespace Frame
variable {b : Book I Q} {z : b.Frame N D}
variable (h : b.Parameters D A R x U r) (hr : Room I D U z.G.card lo)
variable {V : Type} [Fintype V] (v : Layer z lo R x)
variable (vs : V → Layer z lo R x)
variable (lim : Limits z x R) (all : ∀ u, Full (vs u) a f live U)
    (fund : budget a f live h hr vs)
    (rich : ∀ T ∈ z.sets, ∃ u, (vs u).active = T)

include all fund lim

theorem balance :
    (∀ u, ∀ p : Fin (N (vs u).pivot),
      (vs u).free (vs u).pivot p = C (z.inside (vs u).active) (vs u).pivot ∧
      (vs u).extra (vs u).pivot p + C (z.inside (vs u).active) (vs u).pivot = R) ∧
    (∀ u, ∀ j ∈ (vs u).active, j ≠ (vs u).pivot → ∀ p : Fin (N j),
      (vs u).extra j p = 0 ∧ R ≤ (vs u).free j p) :=
  (Gate.forced (fun u => gate a f live h hr (vs u)) (config lim)
    z.pos (priority z.pos).1 (fun u => covers a f live h hr _ (all u)) fund).2

theorem singleton (u : V) (i : ℕ) (e : (vs u).active = {i}) :
    ∀ p : Fin (N i), (vs u).free i p = 0 ∧ (vs u).extra i p = R := by
  have eq := (vs u).mem
  rw [e,mem_singleton] at eq
  have sat := (balance a f live h hr vs lim all fund).1 u
  rw [e,z.no_singleton,eq] at sat
  simpa [C,touching] using sat

include rich in
theorem all_labels (l : ℕ) (hl : l ∈ b.labels) :
    l ∈ live ∧ ∀ j ∈ b.md l, Fintype.card (S j) = Fintype.card (Q j) ∧
      ∃ s : S j, (a j).eligible s (b.pick l j) ∧ ((a j).free s (b.pick l j)).card = 1 := by
  obtain ⟨s,eq⟩ := z.realize l hl
  obtain ⟨u,e⟩ := rich _ (z.shape l hl)
  rw [←e] at eq
  have test : (vs u).active ∈ z.sets := e.symm ▸ z.shape l hl
  have t : (vs u).active ∈ z.inside (vs u).active := mem_filter.mpr ⟨test,Subset.rfl⟩
  have common : ∀ S ∈ z.inside (vs u).active, (vs u).pivot ∈ S := by
    intro S hs
    obtain ⟨hs,sub⟩ := mem_filter.mp hs
    exact z.top _ test _ hs sub _ (vs u).mem (vs u).largest
  obtain ⟨pivot,other⟩ := balance a f live h hr vs lim all fund
  let ex := experiment a f live h _ _ ((vs u).select s).inj_on
  have hit := ex.trial.from_fibres
    ((gate a f live h hr (vs u)).space s) (covers a f live h hr _ (all u) s)
  have mem : l ∈ (ex.tests (vs u).active).labels := mem_filter.mpr ⟨hl,eq.symm⟩
  have intact := ex.trial.intact h.rp t common (fun _ hs => z.thin hs)
    (pivot u (s _)).1 (fun j hj ne => (other u j hj ne (s j)).2)
    (by exact_mod_cast h.xpos) ((vs u).cap test s) hit l mem
  refine ⟨Classical.byContradiction (fun m => intact (.inl m)),fun j hj => ?_⟩
  exact ex.force_slot (t:=(vs u).active) (l:=l) (v:=f l (b.coord l j)) intact hj
    (fun _ ne => if_neg ne)
#print axioms all_labels
#print axioms singleton
end Frame
end Book
end E1189.Joint
