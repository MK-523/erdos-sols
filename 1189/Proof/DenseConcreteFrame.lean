import DenseConcreteBook

/-! # Standard selectors and the complete forward grid -/
noncomputable section
namespace E1189.Dense.Concrete.Data
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2400000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ} (a : Data m E P₀ n)

def frame : a.book.Frame (N s b) s.D where
  g := Concrete.g
  G := range (count s)
  sets := family s
  sel := a.select
  pos := a.positive
  sectionAt := a.sectionAt
  size _ := shape
  shape l hl := by
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg]
    exact lift_family a.base.base w.1.1.property
  realize l hl := by
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg]
    exact a.realize w.1.1.property
  top _ ht _ hu sub _ := family_top ht hu sub

theorem full : a.frame.G = range (count s) := rfl

theorem std (v : Book.Choices (N s b)) (j : ℕ) (hj : j < count s) :
    a.frame.sel v j = ⟨⟨j,hj⟩,v j⟩ := a.select_eq v j hj

theorem complete : Forward.Complete a.frame (b^s.τ) := by
  intro T hT v k hk y
  obtain ⟨P,hP,eq,card⟩ := a.all_sections hT v
  let P' : Big s b := ⟨P,hP⟩
  let l : Fin (grid s b P) := ⟨k,by rw [grid,card]; exact hk⟩
  let e : Tag P' m n := (a.slot P').symm l
  obtain ⟨w,hw,lg,pos,_,fit⟩ := a.write ⟨P',e⟩ y
  exact ⟨w,hw,lg.trans eq,pos.trans (congrArg Fin.val ((a.slot P').apply_symm_apply l)),fit⟩

theorem part (j : J m) (y : Q m j) :
    ∃ l ∈ a.book.labels, j ∈ a.book.md l ∧ a.book.pick l j = y := by
  let P : Big s b := ⟨P₀,(mem_filter.mp a.initial).1⟩
  let V := ({j.val} : Finset m.ι)
  have hv : V ∈ subsets m := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr j.property),singleton_nonempty _⟩
  have pos : 0 < quota m n P₀ V := by
    rw [quota,if_neg (singleton_ne_empty _)]
    apply lt_of_lt_of_le _ (a.bounds (P₀,V) (mem_product.mpr ⟨P.property,hv⟩)).1
    simp [minimum,V]
  let e : Tag P m n := ⟨⟨V,0⟩,mem_sigma.mpr
    ⟨mem_insert_of_mem hv,mem_range.mpr pos⟩⟩
  let u : Cell m n := ⟨P,e⟩
  have hit : j ∈ mask u := mem_filter.mpr ⟨mem_univ _,mem_singleton_self _⟩
  obtain ⟨l,hl,_,_,md,ok⟩ := a.write u (Function.update (defaultPick m) j y)
  have good := md.symm ▸ hit
  exact ⟨l,hl,good,(ok j good).trans (Function.update_self _ _ _)⟩
#print axioms frame
#print axioms complete
#print axioms part
end E1189.Dense.Concrete.Data
