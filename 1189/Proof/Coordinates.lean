import Attach
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Translating a finite grid with arbitrary supports to ℤ -/
namespace E1189.Chain
set_option linter.unusedSectionVars false
open Finset
variable {J L : Type} [Fintype J] (w : J → ℕ)
abbrev Points := ∀ j, Fin (w j)
def Moduli (s : L → Finset J) (l : L) := ∏ j ∈ s l, w j
def ambient := ∏ j, w j

def reduce (pos : ∀ j, 0 < w j) (x : ℤ) : Points w :=
  fun j => ⟨(x % (w j:ℤ)).toNat,by
    have hm : 0 < (w j:ℤ) := Nat.cast_pos.mpr (pos j)
    have := Int.emod_lt_of_pos x hm
    omega⟩

theorem residue_eq (pos : ∀ j, 0 < w j) (x : ℤ) (j : J) :
    x ≡ ((reduce w pos x j).val:ℤ) [ZMOD (w j:ℤ)] := by
  have hm : 0 < (w j:ℤ) := Nat.cast_pos.mpr (pos j)
  simp only [Int.ModEq,reduce,Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'),Int.emod_emod]

theorem reduce_eq (pos : ∀ j, 0 < w j) (x y : ℤ) (j : J) :
    reduce w pos x j = reduce w pos y j ↔ x ≡ y [ZMOD (w j:ℤ)] := by
  constructor
  · intro h
    have t := residue_eq w pos x j
    rw [h] at t
    exact t.trans (residue_eq w pos y j).symm
  · intro h
    exact Fin.ext (congrArg Int.toNat h)

variable (cop : ∀ i j, i ≠ j → (w i).Coprime (w j))
include cop
theorem agree (s : Finset J) (x y : ℤ) :
    x ≡ y [ZMOD ((∏ j ∈ s, w j : ℕ):ℤ)] ↔ ∀ j ∈ s, x ≡ y [ZMOD (w j:ℤ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert i s h ih =>
    have hc : (w i).Coprime (∏ j ∈ s, w j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => cop i j (by rintro rfl; contradiction)
    rw [prod_insert h,combine hc,ih,forall_mem_insert]

theorem realize_sub (s : Finset J) (x : Points w) :
    ∃ a : ℤ, ∀ i ∈ s, a ≡ ((x i).val:ℤ) [ZMOD (w i:ℤ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s h ih =>
    obtain ⟨y,hy⟩ := ih
    have hc : (w i).Coprime (∏ j ∈ s, w j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => cop i j (by rintro rfl; contradiction)
    obtain ⟨z,hz,hs⟩ := crt hc (x i).val y
    refine ⟨z,?_⟩
    rw [forall_mem_insert]
    refine ⟨hz,fun j hj => ?_⟩
    exact ((agree w cop s z y).mp hs j hj).trans (hy j hj)

theorem all_points (pos : ∀ j, 0 < w j) (x : Points w) :
    ∃ y, reduce w pos y = x := by
  obtain ⟨y,hy⟩ := realize_sub w cop univ x
  refine ⟨y,funext fun j => ?_⟩
  have t := (residue_eq w pos y j).symm.trans (hy j (mem_univ _))
  exact Fin.ext (Int.natCast_modEq_iff.mp t |>.eq_of_lt_of_lt (Fin.isLt _) (Fin.isLt _))

theorem transfer (s : L → Finset J) (pos : ∀ j, 0 < w j)
    (fwd : ∃ f : L → Points w, ∀ x : Points w, ∃ l, ∀ j ∈ s l, x j = f l j)
    (back : ∀ (use : L → Prop) (f : L → Points w),
      (∀ x : Points w, ∃ l, use l ∧ ∀ j ∈ s l, x j = f l j) → ∀ l, use l) :
    Realized (Moduli w s) ∧ Essential (Moduli w s) := by
  constructor
  · obtain ⟨f,hf⟩ := fwd
    choose a ha using fun l => all_points w cop pos (f l)
    refine ⟨a,fun x => ?_⟩
    obtain ⟨l,hl⟩ := hf (reduce w pos x)
    refine ⟨l,(agree w cop (s l) x (a l)).mpr fun j hj => ?_⟩
    rw [← reduce_eq w pos,ha]
    exact hl j hj
  · intro a use ha
    apply back use (fun l => reduce w pos (a l))
    intro x
    obtain ⟨y,rfl⟩ := all_points w cop pos x
    obtain ⟨l,hu,hl⟩ := ha y
    exact ⟨l,hu,fun j hj => (reduce_eq w pos _ _ _).mpr ((agree w cop (s l) _ _).mp hl j hj)⟩

omit cop in
theorem outer_dvd (s : L → Finset J) (l : L) : Moduli w s l ∣ ambient w :=
  Finset.prod_dvd_prod_of_subset _ _ _ (subset_univ _)

omit cop in
theorem outer_large (s : L → Finset J) (l : L) (ne : (s l).Nonempty)
    (hw : ∀ j, 1 < w j) : 1 < Moduli w s l := by
  obtain ⟨j,hj⟩ := ne
  have pos : 0 < ∏ i ∈ s l, w i := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_of_lt (hw i)).ne')
  exact (hw j).trans_le (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem w hj))

#print axioms transfer
end E1189.Chain
