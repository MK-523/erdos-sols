import SharpGrid
import SharpMomentMixture

/-! # Exact counts of cylinders in the active grid -/
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {R : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {Ω L : Type} [Fintype Ω]

abbrev Cell (T : Finset ℕ) (d : ℕ → ℕ) := ∀ i : T, Fin (d i)

def cylinder (T S : Finset ℕ) (d : ℕ → ℕ) (t : ℕ → ℕ) : Finset (Cell T d) :=
  univ.filter fun w => ∀ i : T, i.val ∈ S → (w i).val = t i.val

theorem cell_volume (T : Finset ℕ) (d : ℕ → ℕ) :
    (Fintype.card (Cell T d) : ℚ) = volume d T := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, volume]
  exact prod_attach T (fun i => (d i : ℚ))

theorem cell_pos (ht : ∀ j ∈ T, 0 < d j) : 0 < volume d T :=
  prod_pos fun j hj => Nat.cast_pos.mpr (ht j hj)

theorem cylinder_le (T S : Finset ℕ) (d : ℕ → ℕ) (t : ℕ → ℕ) :
    ((cylinder T S d t).card : ℚ) ≤ volume d (T \ S) := by
  let trim : ↥(cylinder T S d t) → Cell (T \ S) d := fun w i =>
    w.val ⟨i.val,(mem_sdiff.mp i.property).1⟩
  have inj : Function.Injective trim := by
    intro x y h
    apply Subtype.ext
    funext j
    by_cases hj : j.val ∈ S
    · apply Fin.ext
      exact ((mem_filter.mp x.property).2 j hj).trans ((mem_filter.mp y.property).2 j hj).symm
    · exact congrFun h ⟨j.val,mem_sdiff.mpr ⟨j.property,hj⟩⟩
  rw [← cell_volume]
  apply Nat.cast_le.mpr
  simpa using Fintype.card_le_of_injective trim inj

theorem cylinder_fraction (hs : S ⊆ T) (ht : ∀ j ∈ T, 0 < d j) (t : ℕ → ℕ) :
    ((cylinder T S d t).card : ℚ) ≤ volume d T / volume d S := by
  apply (le_div_iff₀ (cell_pos (fun i hi => ht i (hs hi)))).mpr
  apply (mul_le_mul_of_nonneg_right (cylinder_le T S d t)
    (cell_pos (fun i hi => ht i (hs hi))).le).trans
  exact (prod_sdiff hs (f:=fun i => (d i : ℚ))).le

/-- Each support can have any finite number of actual passing labels.
The same residue tuple can occur repeatedly. -/
def GridCovered (T : Finset ℕ) (d : ℕ → ℕ) (F : Finset (Finset ℕ))
    (labels : Finset ℕ → Finset L) (t : Finset ℕ → L → ℕ → ℕ) : Prop :=
  ∀ w : Cell T d, ∃ S ∈ F, ∃ i ∈ labels S, w ∈ cylinder T S d (t S i)

theorem grid_inequality (labels : Finset ℕ → Finset L)
    (t : Finset ℕ → L → ℕ → ℕ) (hs : ∀ S ∈ F, S ⊆ T)
    (ht : ∀ j ∈ T, 0 < d j) (hc : GridCovered T d F labels t) :
    1 ≤ ∑ S ∈ F, ((labels S).card : ℚ) / volume d S := by
  let row (S : Finset ℕ) := (labels S).biUnion (fun i => cylinder T S d (t S i))
  have covers : (univ : Finset (Cell T d)) ⊆ F.biUnion row := by
    intro w _
    obtain ⟨S,hS,i,hi,hit⟩ := hc w
    exact mem_biUnion.mpr ⟨S,hS,mem_biUnion.mpr ⟨i,hi,hit⟩⟩
  have cnt : Fintype.card (Cell T d) ≤ ∑ S ∈ F, ∑ i ∈ labels S, (cylinder T S d (t S i)).card := by
    rw [← card_univ]
    exact (card_le_card covers).trans (card_biUnion_le.trans (sum_le_sum fun S _ => card_biUnion_le))
  apply le_of_mul_le_mul_right _ (cell_pos ht)
  rw [one_mul, sum_mul]
  calc
    _ ≤ ∑ S ∈ F, ∑ i ∈ labels S, ((cylinder T S d (t S i)).card : ℚ) := by
      rw [← cell_volume]; exact_mod_cast cnt
    _ ≤ ∑ S ∈ F, ∑ _i ∈ labels S, volume d T / volume d S :=
      sum_le_sum fun S hv => sum_le_sum fun _ _ => cylinder_fraction (hs S hv) ht _
    _ = _ := by
      apply sum_congr rfl
      intro S _
      rw [sum_const,nsmul_eq_mul]
      ring

#print axioms grid_inequality
end E1189.Sharp
