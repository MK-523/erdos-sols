import DenseConcreteCount
import JointLocal

/-! # The large-tuple price and support count for the plan -/
noncomputable section
namespace E1189.Dense.Concrete.Data
open Finset SharpTail Joint Sharp
open scoped Classical
set_option maxHeartbeats 2600000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ P T : Finset ℕ} {n : Row m → ℕ} (a : Data m E P₀ n)

include a in
theorem height (hp : P ∈ tuples s b) :
    (∏ p ∈ P,p) ≤ b^(2*s.r-s.β) := by
  have bp := (mem_filter.mp hp).2
  have val := (support_bounds a.base.base P
    (fun _ hi => band_prime (bp.primes _ hi)) bp.separate).2
  have := bp.allowed.high
  exact val.trans (Nat.pow_le_pow_right a.base.pos (by omega))

theorem supports_cap : a.book.supports.card ≤ x := by
  have sub : a.book.supports ⊆ (tuples s b).image (lift s b) := by
    intro R hr
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
    obtain ⟨w,rfl⟩ := a.labels.mp hl
    rw [a.lg]
    exact mem_image_of_mem _ w.1.1.property
  exact ((card_le_card sub).trans card_image_le).trans ((tuple_cost a.base).trans
    ((Nat.pow_le_pow_right a.base.pos (Nat.sub_le _ _)).trans a.base.left))

theorem volume_cap {d R : ℕ} (c : Plan a.frame d R) (same : c.p = p s b)
    (T : Finset ℕ) (ht : T ∈ a.frame.sets) (v : Book.Choices (N s b)) :
    volume (fun j => c.ceiling j (v j)) T ≤ x := by
  obtain ⟨P,hp,eq,_⟩ := a.all_sections ht v
  have inj : Set.InjOn (a.select v) (↑T : Set ℕ) := a.frame.section_inj v |>.mono (shape ht).2.2
  have image : T.image (p s b ∘ a.select v) = P := by
    rw [←image_image,←eq,lift_image hp]
  have price : (∏ p ∈ P,p) ≤ x :=
    (a.height hp).trans ((Nat.pow_le_pow_right a.base.pos (Nat.sub_le _ _)).trans a.base.left)
  apply le_trans _ (Nat.cast_le (α:=ℚ) |>.mpr price)
  unfold volume
  rw [←image,prod_image ((p_inj s a.base.base).comp_injOn inj),Nat.cast_prod]
  apply le_of_eq
  apply prod_congr rfl
  intro j hj
  have small := mem_range.mp ((shape ht).2.2 hj)
  change (c.ceiling j (v j) : ℚ) = (p s b (a.select v j) : ℚ)
  unfold Plan.ceiling
  rw [dif_pos small,same,a.select_eq v _ small]

#print axioms supports_cap
#print axioms volume_cap
end E1189.Dense.Concrete.Data
