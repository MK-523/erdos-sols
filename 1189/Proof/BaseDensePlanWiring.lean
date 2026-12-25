import BaseDensePlanReel
import DenseConcrete

/-! # Joint assignment of actual large, medium and auxiliary primes -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000

variable {t b x : ℕ} {s : Scale t} {m : Partition s b x}


abbrev Wiring (m : Partition s b x) :=
  Aux.Coordinates s b (K₀ s) (Fin (count s)) (Fin (count s) ⊕ J m)

theorem count_le (s : Scale t) : count s ≤ s.r := by unfold count;omega

theorem wiring (m : Partition s b x) (hb : Numeric.threshold s (K₀ s) ≤ b) :
    Nonempty (Wiring m) := by
  apply Aux.coordinates (max_le_iff.mp hb).1
  · rw [Fintype.card_fin];exact count_le s
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  exact Nat.add_le_add (count_le s) m.count

theorem count_upper {Y : Type} [Fintype Y] (p : Y → ℕ) (inj : Function.Injective p)
    {u v : ℕ} (mem : ∀ i, p i ∈ band u v) : Fintype.card Y ≤ v := by
  have sub : univ.image p ⊆ Icc 1 v := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨(band_prime (mem i)).pos,(mem_Ioc.mp (mem_filter.mp (mem i)).1).2⟩
  simpa only [card_image_of_injective _ inj,card_univ,Nat.card_Icc,Nat.add_sub_cancel]
    using card_le_card sub

theorem large_size (h : s.At b x) : Fintype.card (I s b) ≤ b^(s.r-s.c) :=
  count_upper (p s b) (p_inj s h.base) (p_range h.base)

theorem medium_size (m : Partition s b x) : Fintype.card (Sigma (Q m)) ≤ b^s.c :=
  count_upper (q m) (q_inj m) (q_mem m)

theorem group_large (h : s.At b x) (i : Fin (count s)) : N s b i.val ≤ b^(s.r-s.c) := by
  apply le_trans _ (large_size h)
  rw [←Fintype.card_fin (N s b i.val)]
  exact Fintype.card_le_of_injective (fun j => (⟨i,j⟩ : I s b))
    (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)

theorem group_medium (m : Partition s b x) (h : s.At b x) (j : J m) :
    Fintype.card (Q m j) ≤ b^(s.r-s.c) := by
  have := s.bounds
  apply le_trans _ ((medium_size m).trans (Nat.pow_le_pow_right h.pos (by omega : s.c ≤ s.r-s.c)))
  exact Fintype.card_le_of_injective (fun i => (⟨j,i⟩ : Sigma (Q m)))
    (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)

theorem p_room (h : s.At b x) (i : I s b) : p s b i ∈ band (b^s.c) (b^s.r) := by
  obtain ⟨a,pr⟩ := mem_filter.mp (p_range h.base i)
  obtain ⟨lo,hi⟩ := mem_Ioc.mp a
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans (Nat.pow_le_pow_right h.pos (Nat.sub_le _ _))⟩,pr⟩

theorem p_lo (h : s.At b x) (i : I s b) : b^s.c ≤ p s b i :=
  (mem_Ioc.mp (mem_filter.mp (p_range h.base i)).1).1.le

theorem K_two (s : Scale t) : 2 ≤ K₀ s :=
  s.tol.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem enough (m : Partition s b x) (hb : Numeric.threshold s (K₀ s) ≤ b)
    (j : J m) (i : Q m j) : 12*Fintype.card (Q m j) ≤ reelQuota s (q m ⟨j,i⟩) := by
  rw [Fintype.card_coe]
  exact Numeric.medium_cap m (K_two s) hb j.property i.property le_rfl

#print axioms wiring
#print axioms enough
end E1189.Dense.Concrete
