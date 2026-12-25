import BaseDenseLimits
import JointPlan
import JointExtraCount

/-! # Uniform trigger allocations with a fixed number of digits -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x n r a : ℕ} {s : Scale t}

def balanced (T : Type) [Fintype T] [Nonempty T] (n r a : ℕ)
    (fit : Fintype.card T * a + r ≤ n) : Reel T n r a := by
  let U := range (Fintype.card T * a)
  let e : ↥U ≃ T × Fin a := Fintype.equivOfCardEq
    (by simp [U])
  let digit := fun z : ℕ => if h : z ∈ U then (e ⟨z,h⟩).1 else Classical.choice inferInstance
  refine ⟨range (n - (Fintype.card T * a + r)),U,digit,?_,?_⟩
  · unfold U
    rw [card_range,card_range]
    omega
  intro d
  let f := fun t : Fin a => (e.symm (d,t)).val
  have inj : Function.Injective f := by
    intro i j h
    exact (Prod.mk.inj (e.symm.injective (Subtype.ext h))).2
  have sub : univ.image f ⊆ U.filter (fun t => digit t = d) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi := (e.symm (d,i)).property
    exact mem_filter.mpr ⟨hi,by simp only [f,digit,dif_pos hi,Subtype.coe_eta,e.apply_symm_apply]⟩
  have le := card_le_card sub
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le

theorem reel_size {T : Type} (L : Reel T n r a) : Fintype.card L.Label = n-r := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  have := L.size
  omega

def reelQuota (s : Scale t) (n : ℕ) := n / 2 / (Aux.digits s.r s.c+1)

theorem reelQuota_size (s : Scale t) (n : ℕ) (hr : 2*r ≤ n) :
    (Aux.digits s.r s.c + 1) * reelQuota s n + r ≤ n := by
  have h : (Aux.digits s.r s.c+1) * reelQuota s n ≤ n/2 := Nat.mul_div_le _ _
  omega

def bigReel (h : s.At b x) (hn : b^s.c ≤ n) :
    Reel (Option (Fin (Aux.digits s.r s.c))) n (b^s.τ) (reelQuota s n) := by
  apply balanced
  rw [Fintype.card_option,Fintype.card_fin]
  apply reelQuota_size
  apply (Nat.mul_le_mul_right _ h.base).trans
  rw [←pow_succ']
  have := Numeric.scale_info s
  exact (Nat.pow_le_pow_right h.pos (by omega : s.τ+1 ≤ s.c)).trans hn

def mediumReel (s : Scale t) (hn : 2 ≤ n) :
    Reel (Fin (Aux.digits s.r s.c)) n 1 (reelQuota s n) := by
  haveI : Nonempty (Fin (Aux.digits s.r s.c)) :=
    ⟨⟨0,by unfold Aux.digits;omega⟩⟩
  apply balanced
  rw [Fintype.card_fin]
  apply le_trans _ (reelQuota_size s n (by omega : 2*1 ≤ n))
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

#print axioms balanced
#print axioms bigReel
#print axioms mediumReel
end E1189.Dense.Concrete
