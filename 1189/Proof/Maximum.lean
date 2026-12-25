import Weight
import Density

/-! # The maximum and the admissible sizes

The neighbour bound permits only a power of two above 3·2^(k−3).
That power is ruled out by the need for a second distinct multiple.
The binary lift attains the resulting sharp bound for every k ≥ 5.
-/
namespace E1189
open Finset

theorem max_member {S : Finset ℕ} (hs : Irred S) : S.sup id ∈ S := by
  obtain ⟨a,ha⟩ := hs.2.1
  obtain ⟨d,hd,_⟩ := ha 0
  obtain ⟨m,hm,h⟩ := exists_mem_eq_sup S ⟨d,hd⟩ id
  rw [h]
  exact hm

theorem admissible {S : Finset ℕ} (hs : Irred S) : 5 ≤ S.card := by
  by_contra h
  have b := member_bound hs (max_member hs)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card-1 ≤ 3 by omega)
  have hl : S.sup id ≤ 8 := by norm_num at hp; omega
  have hc := (pool_spec hs).mpr hl
  have he : pool 8 = ∅ := by decide +kernel
  have hm := hc (max_member hs)
  rw [he] at hm
  exact notMem_empty _ hm

theorem maximum_bound {S : Finset ℕ} (hs : Irred S) :
    S.sup id ≤ 3*2^(S.card-3) := by
  have hk := admissible hs
  have hm := max_member hs
  rcases member_bound hs hm with e|h
  · have hpow : 2^(S.card-2+1) ∣ S.sup id := by
      rw [e,show S.card-2+1 = S.card-1 by omega]
    have excl := power_cutoff hs le_rfl hm Nat.prime_two _ hpow
    rw [e] at excl
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by omega : S.card-1 < S.card-2+2)) excl).elim
  · rw [show S.card-1 = S.card-3+2 by omega,pow_add] at h
    norm_num at h
    omega

theorem attains_maximum (k : ℕ) (hk : 5 ≤ k) :
    3*2^(k-3) ∈ Largest k := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨_,seed,by decide +kernel,by decide +kernel⟩
  | succ k hk ih =>
    obtain ⟨S,hs,hkS,hmax⟩ := ih
    have hcard : (lift2 S).card = k+1 := by rw [lift_count hs.1,hkS]
    refine ⟨lift2 S,lift_irred hs,hcard,le_antisymm ?_ ?_⟩
    · exact hcard ▸ maximum_bound (lift_irred hs)
    · have h : 2 * S.sup id ∈ lift2 S :=
        mem_insert_of_mem (mem_image_of_mem _ (max_member hs))
      have hl : 2 * S.sup id ≤ (lift2 S).sup id := Finset.le_sup (f:=id) h
      rw [hmax] at hl
      rw [show k+1-3=k-3+1 by omega,pow_succ]
      omega

theorem exact_maximum (k : ℕ) (hk : 5 ≤ k) :
    IsGreatest (Largest k) (3*2^(k-3)) := by
  refine ⟨attains_maximum k hk,?_⟩
  rintro v ⟨S,hs,rfl,rfl⟩
  exact maximum_bound hs

theorem nonempty_iff (k : ℕ) : (Largest k).Nonempty ↔ 5 ≤ k := by
  constructor
  · rintro ⟨_,S,hs,rfl,_⟩
    exact admissible hs
  · intro hk
    exact ⟨_,attains_maximum k hk⟩

#print axioms exact_maximum
#print axioms nonempty_iff

end E1189

