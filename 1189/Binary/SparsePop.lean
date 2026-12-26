import Moments1189

/-!
# Counting occupied binary blocks at arbitrary distinct positions

The positions need not be consecutive. Removing the lowest occupied
position leaves a multiple of the next block boundary.
-/

namespace E1189.Binary
open Finset

private theorem pop_shift (w x : ℕ) : Pure.pop (2^w * x) = Pure.pop x := by
  have h := Pure.pop_join (b := x) (show 0 < (2:ℕ)^w by positivity)
  simpa only [zero_add,show Pure.pop 0 = 0 by simp [Pure.pop]] using h

private theorem pop_low {b j x t : ℕ} (hx : x < 2^b)
    (ht : (2^b)^(j+1) ∣ t) :
    Pure.pop ((2^b)^j * x + t) = Pure.pop x + Pure.pop t := by
  obtain ⟨c,rfl⟩ := ht
  rw [pow_succ, mul_assoc, ← mul_add, ← pow_mul, pop_shift, Pure.pop_join hx,
    pop_shift, pop_shift]

theorem sparse_pop {α : Type} (D : Finset α) (q z : α → ℕ) (m : ℕ)
    (hq : Function.Injective q) (hz : ∀ a ∈ D, z a < 2^m) :
    Pure.pop ((2^m-1) * ∑ a ∈ D, (2^(2*m))^(q a) * z a) =
      ∑ a ∈ D, (if z a = 0 then 0 else m) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hD
    · simp [Pure.pop]
    obtain ⟨a,ha,hmin⟩ := exists_min_image D q hD
    have next (i) (hi : i ∈ D.erase a) : q a + 1 ≤ q i := by
      obtain ⟨ne,hm⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (hmin i hm) (fun e => ne (hq e.symm))
    have ht : (2^(2*m))^(q a+1) ∣
        (2^m-1) * ∑ i ∈ D.erase a, (2^(2*m))^(q i) * z i :=
      dvd_mul_of_dvd_right (dvd_sum fun i hi =>
        dvd_mul_of_dvd_left (pow_dvd_pow _ (next i hi)) _) _
    have hx : (2^m-1) * z a < 2^(2*m) := by
      rw [two_mul,pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_lt
        (Nat.mul_lt_mul_of_pos_left (hz _ ha) (by positivity))
    have step := ih (D.erase a) (erase_ssubset ha)
      (fun i hi => hz i (mem_of_mem_erase hi))
    rw [← add_sum_erase _ _ ha,← add_sum_erase D (fun i => if z i = 0 then 0 else m) ha,
      mul_add,mul_left_comm (2^m-1) ((2^(2*m))^(q a)),pop_low hx ht,
      Pure.pop_stamp (hz _ ha),step]

#print axioms sparse_pop
end E1189.Binary
