import SharpTrial
import SharpAvoidMultiplicity
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

open SharpMoment SharpMoment.Test SharpAvoid
variable {Q L I : Type} [Fintype Q] [DecidableEq Q] {W : Q → Type} [∀ q, Fintype (W q)]
variable {x : ℚ}

/-- A finite instance at a given good medium outcome. Coordinates are actual
large primes, indexed by I. The field selected takes the active groups to
the corresponding primes. Membership in the active rows implies the
appropriate medium conditions for the same label. -/
structure Fibre (I L : Type) [DecidableEq I] [Fintype I]
    (T : Finset ℕ) (d : ℕ → ℕ) (F : Finset (Finset ℕ)) (passed : Finset ℕ → Finset L) where
  widths : I → ℕ
  labels : Finset L
  supp : L → Finset I
  value : L → I → ℕ
  sel : ℕ → I
  inj : Set.InjOn sel ↑T
  size : ∀ j ∈ T, widths (sel j) = d j
  nonempty : ∀ i ∉ T.image sel, 0 < widths i
  matchRow : ∀ e ∈ labels, supp e ⊆ T.image sel →
    ∃ S ∈ F, e ∈ passed S ∧ S.image sel = supp e
  bound : ℕ
  degree : ℕ
  pos : 0 < degree
  arity : ∀ e ∈ labels, (supp e).card ≤ degree
  mult : Multiplicity labels supp bound
  room : ∀ i ∉ T.image sel, (1 / (widths i:ℚ)) *
      (bound * (1 + ∑ j, SharpAvoid.charge (fun r => Fin (widths r)) (T.image sel) j)^degree)
        ≤ 1 / (4 * (degree:ℚ))

namespace Fibre
variable [DecidableEq I] [Fintype I] {passed : Finset ℕ → Finset L}
variable (b : Fibre I L T d F passed)

def Blankets := ∀ z : ∀ i, Fin (b.widths i),
  ∃ e ∈ b.labels, ∀ i ∈ b.supp e, (z i).val = b.value e i

theorem cylinders (cov : b.Blankets) :
    GridCovered T d F passed (fun _ e j => b.value e (b.sel j)) := by
  intro y
  have lift : ∀ i ∈ T.image b.sel, ∃ j : T, b.sel j.val = i := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_image.mp hi
    exact ⟨⟨j,hj⟩,hij⟩
  choose g hg using lift
  let chosen : ∀ i ∈ T.image b.sel, Fin (b.widths i) := fun i h =>
    ⟨(y (g i h)).val, by
      have lim := (y (g i h)).isLt
      have hq : b.widths i = d (g i h) := (congrArg b.widths (hg i h)).symm.trans
        (b.size _ (g i h).property)
      exact hq.symm ▸ lim⟩
  have covers := SharpAvoid.gridOfMultiplicity (W:=fun i => Fin (b.widths i))
    b.labels b.supp (fun e i v => v.val = b.value e i) (T.image b.sel)
    (fun i h => ⟨⟨0,b.nonempty i h⟩⟩)
    (fun _ _ _ _ _ _ ha hb => Fin.ext (ha.trans hb.symm)) b.pos b.arity b.mult
    (by simpa only [Fintype.card_fin] using b.room) cov chosen
  obtain ⟨e,he,sub,hits⟩ := covers
  obtain ⟨S,hs,mem,id⟩ := b.matchRow e he sub
  refine ⟨S,hs,e,mem,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro j hj
  have member : b.sel j.val ∈ b.supp e := by rw [← id]; exact mem_image_of_mem _ hj
  have inc := sub member
  have spec := hits _ inc member
  change (y (g (b.sel j.val) inc)).val = b.value e (b.sel j.val) at spec
  have eq : g (b.sel j.val) inc = j := Subtype.ext
    (b.inj (g _ inc).property j.property (hg _ inc))
  rwa [eq] at spec

end Fibre
variable [DecidableEq I] [Fintype I]

namespace Trial
variable (a : Trial Q L W F R x)

/-- The local lemma and the exact weighted cylinder bound in one test. -/
theorem from_fibres
    (ff : ∀ w ∈ a.good, Fibre I L T d F (a.passed w))
    (h : ∀ w (hw : w ∈ a.good), (ff w hw).Blankets) : a.HitsGrid T d := by
  intro w hw
  exact ⟨_,(ff w hw).cylinders (h w hw)⟩

theorem necessary_label (hr : 0 < R) (ht : T ∈ F) (common : ∀ S ∈ F, i ∈ S)
    (sub : ∀ S ∈ F, S ⊆ T) (eq : d i = C F i)
    (rest : ∀ j ∈ T, j ≠ i → R ≤ d j)
    (hx : 2 ≤ x) (size : volume d T ≤ x)
    (ff : ∀ w ∈ a.good, Fibre I L T d F (a.passed w))
    (h : ∀ w (hw : w ∈ a.good), (ff w hw).Blankets) :
    ∀ l ∈ (a.tests T).labels, ¬a.Missing T l :=
  a.intact hr ht common sub eq rest hx size (a.from_fibres ff h)

#print axioms necessary_label
end Trial
end E1189.Sharp
