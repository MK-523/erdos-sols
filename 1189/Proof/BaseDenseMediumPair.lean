import BaseDensePair
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {b d c K t x m n p q : ℕ} {i : ℕ × ℕ}

open E1189.SharpTail.Dyadic

theorem medium_pair (hd : 3 ≤ d) (hc : d < c) (ht : 2 ≤ t) (hk : t*(c+4) ≤ K)
    (hb : 4*K*(d+2) < b) (hs : (16*d)^(2*(16*d)) ≤ b) :
    ∃ m : Medium b d c K t x, ∃ i ∈ m.I, (m.G i).card = 2 ∧ m.U i ≤ b^(d+1) := by
  let P := band (b^d) (b^c)
  have hck := (Nat.le_mul_of_pos_left (c+4) (show 0 < t by omega)).trans hk
  have kn : 0 < K := by omega
  have bk := (Nat.le_mul_of_pos_right (4*K) (show 0 < d+2 by omega)).trans hb.le
  have low : ∀ p ∈ P, 2*K ≤ p := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have k := Nat.le_self_pow (show d ≠ 0 by omega) b
    omega
  have high : ∀ p ∈ P, p ≤ b^c := fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2
  have pos : ∀ p ∈ P, 0 < p := fun _ h => (band_prime h).pos
  obtain ⟨u,refines,num,pair⟩ := split_exists hd hc kn hb hs
  have union : (P.image u).biUnion (sectionOf P u) = P := by
    ext p
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,fun h =>
      ⟨_,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩⟩
  have dis : Set.PairwiseDisjoint (↑(P.image u) : Set (ℕ × ℕ)) (sectionOf P u) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have col := collisions_scaled x (P.image u) (sectionOf P u)
    (fun _ _ _ hp => pos _ (mem_filter.mp hp).1) dis
    (fun _ hi => small_mass (section_ne hi) kn fun _ hp => section_price refines low pos hp)
  rw [union] at col
  have cost : (t:ℚ) * ((1:ℚ)/K * mu P) ≤ 1 := by
    rw [one_div,←mul_assoc,←div_eq_mul_inv,div_mul_eq_mul_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr kn)).mpr
    rw [one_mul]
    apply (mul_le_mul_of_nonneg_left (total_mass (by omega : 2 ≤ d) hc.le (by omega)) (Nat.cast_nonneg _)).trans
    exact_mod_cast hk
  have z := mul_le_mul_of_nonneg_left col (Nat.cast_nonneg t)
  rw [mul_left_comm] at z
  have a := z.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg x))
  rw [mul_one] at a
  let m : Medium b d c K t x := {
    ι := ℕ × ℕ
    I := P.image u
    G := sectionOf P u
    group := u
    U := fun i => (sectionOf P u i).sup id
    count := num
    exact_band := union
    dis := dis
    inhabited := fun _ hi => section_ne hi
    member := fun _ h => ⟨mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩
    fits := fun _ hi _ h => section_fits refines pos hi h
    top := fun _ hi => high _ (mem_filter.mp (sup_mem hi)).1
    price := fun _ hi => section_price refines low pos (sup_mem hi)
    loss := by exact_mod_cast a }
  exact ⟨m,pair⟩

#print axioms medium_pair
end E1189.SharpTail
