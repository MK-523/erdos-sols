import SharpDeficit

namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def toll (x : ℕ) := ∑ p ∈ largePrimes x, x/p
def profile (x : ℕ) := x - toll x

theorem profile_eq (x : ℕ) : profile x =
    ((Icc 1 x).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p*p ≤ x).card := by
  let A := (largePrimes x).biUnion (multiplesTo x)
  have size : A.card = toll x := by
    unfold A toll
    rw [Finset.card_biUnion (multiple_disjoint x)]
    exact sum_congr rfl fun p hp => multiple_size x (mem_filter.mp hp).2.1
  have sub : A ⊆ Icc 1 x := by
    intro d hd
    obtain ⟨p,hp,mem⟩ := mem_biUnion.mp hd
    obtain ⟨lo,hi,_⟩ := multiple_info (mem_filter.mp hp).2.1 mem
    exact mem_Icc.mpr ⟨lo.le,hi⟩
  have eq : ((Icc 1 x).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p*p ≤ x) = Icc 1 x \ A := by
    ext d
    rw [mem_filter,mem_sdiff]
    refine and_congr_right fun hd => ⟨?_,?_⟩
    · intro h ha
      obtain ⟨p,hp,mem⟩ := mem_biUnion.mp ha
      obtain ⟨pr,big⟩ := (mem_filter.mp hp).2
      exact big.not_ge (h p pr (multiple_info pr mem).2.2)
    · intro h p hp dv
      by_contra! big
      have ⟨ld,ud⟩ := mem_Icc.mp hd
      have le := Nat.le_of_dvd ld dv
      apply h
      refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,big⟩,?_⟩
      have pos := (Nat.le_div_iff_mul_le hp.pos).mpr (show 1*p ≤ d by omega)
      refine mem_image.mpr ⟨d/p-1,mem_range.mpr ?_,?_⟩
      · have hle : d/p ≤ x/p := Nat.div_le_div_right ud
        omega
      · rw [Nat.sub_add_cancel pos,Nat.div_mul_cancel dv]
  rw [eq,card_sdiff_of_subset sub,size,profile]
  simp

theorem accounting (x : ℕ) : profile x + toll x = x := by
  obtain rfl|pos := Nat.eq_zero_or_pos x
  · simp [profile,toll,largePrimes]
  have h := pool_size_bound pos
  unfold profile toll
  omega

#print axioms profile_eq
end E1189.SharpPool
