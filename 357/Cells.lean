import Correlation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 1500000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

private def slot (x : ℝ) (hx : |x| ≤ 1) : Fin 32 :=
  ⟨⌊8 * (x+1)⌋.toNat, by
    have xr := (abs_le.mp hx).2
    have lt : (⌊8 * (x+1)⌋ : ℝ) < ((32 : ℤ) : ℝ) := by
      norm_num
      linarith [Int.floor_le (8 * (x+1))]
    have := Int.cast_lt.mp lt
    omega⟩

private lemma slot_close {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
    (he : slot x hx = slot y hy) : |x-y| ≤ 1/8 := by
  have a : 0 ≤ ⌊8 * (x+1)⌋ := Int.floor_nonneg.mpr (by linarith [(abs_le.mp hx).1])
  have b : 0 ≤ ⌊8 * (y+1)⌋ := Int.floor_nonneg.mpr (by linarith [(abs_le.mp hy).1])
  have c : ⌊8 * (x+1)⌋.toNat = ⌊8 * (y+1)⌋.toNat := congrArg Fin.val he
  have eq : ⌊8 * (x+1)⌋ = ⌊8 * (y+1)⌋ := by omega
  have u := Int.floor_le (8 * (x+1))
  have v := Int.lt_floor_add_one (8 * (x+1))
  rw [eq] at u v
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le (8 * (y+1)),Int.lt_floor_add_one (8 * (y+1))]

private def tile (x : G) : Fin 32 × Fin 32 :=
  (slot (ZMod.stdAddChar x).re ((Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le),
   slot (ZMod.stdAddChar x).im ((Complex.abs_im_le_norm _).trans (AddChar.norm_apply _ _).le))

private lemma tile_close {x y : G} (h : tile x = tile y) :
    ‖ZMod.stdAddChar x - ZMod.stdAddChar y‖ ≤ (1:ℝ)/4 := by
  unfold tile at h
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  linarith only [slot_close e₁,slot_close e₂]

theorem phase_cell (R : Finset G) {α : Type} (P : Finset α) (x : α → G) :
    ∃ Q : Finset α, Q ⊆ P ∧ P.card ≤ 1024^R.card * Q.card ∧
    ∀ a ∈ Q, ∀ b ∈ Q, ∀ r ∈ R,
      ‖ZMod.stdAddChar (r*x a) - ZMod.stdAddChar (r*x b)‖ ≤ (1:ℝ)/4 := by
  classical
  let S := (univ : Finset (↥R → Fin 32 × Fin 32))
  let col (a : α) (r : ↥R) := tile (r.val * x a)
  let fiber (z : ↥R → Fin 32 × Fin 32) := P.filter (fun a => col a = z)
  have sz : S.card = 1024^R.card := by
    simp [S]
  have ne : S.Nonempty := ⟨fun _ => (0,0),mem_univ _⟩
  obtain ⟨z,_,hm⟩ := exists_max_image S (fun u => (fiber u).card) ne
  refine ⟨fiber z,filter_subset _ _,?_,?_⟩
  · calc
      P.card = ∑ u ∈ S, (fiber u).card :=
        card_eq_sum_card_fiberwise (f:=col) (by intro a _;exact mem_univ _)
      _ ≤ ∑ _u ∈ S, (fiber z).card := sum_le_sum hm
      _ = _ := by rw [sum_const,sz,smul_eq_mul]
  · intro a ha b hb r hr
    have e : col a = col b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact tile_close (congrFun e ⟨r,hr⟩)

end Echo357
#print axioms Echo357.phase_cell

