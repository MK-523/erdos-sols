import NetworkCharge

namespace E552.Network
open E552.Defect
variable {N x r g d p : Nat} {G H : Rows}

theorem mass_row
    (outgoing : ∀ x, x<N → (L N G H x).length=r)
    (incoming : ∀ z, z<N →
      ((V N).filter fun y => decide (z ∈ L N G H y)).length=r)
    (hx : x<N) :
    S (V N) (overlap N G H x) = r*r := by
  calc
    _ = S (V N) (fun y => S (L N G H x)
        (fun z => if z ∈ L N G H y then 1 else 0)) := by
      refine S_eq fun y _ => ?_
      rw [S_mem]
      rfl
    _ = S (L N G H x) (fun z => S (V N)
        (fun y => if z ∈ L N G H y then 1 else 0)) := S_swap _ _ _
    _ = S (L N G H x) (fun _ => r) := by
      refine S_eq fun z hz => ?_
      have h := S_filter (V N) (fun y => decide (z ∈ L N G H y)) (fun _ => 1)
      rw [S_const,Nat.mul_one,incoming z (mem_L.mp hz).1] at h
      simp only [decide_eq_true_eq] at h
      exact h.symm
    _ = _ := by rw [S_const,outgoing x hx]

/-- Evaluate the sum of common out-neighbor counts at one basepoint.
The diagonal x=y is omitted. -/
theorem mean_row
    (outgoing : ∀ x, x<N → (L N G H x).length=r)
    (incoming : ∀ z, z<N →
      ((V N).filter fun y => decide (z ∈ L N G H y)).length=r)
    (hx : x<N) :
    S (V N) (fun y => if x=y then 0 else overlap N G H x y) = r*(r-1) := by
  have full := mass_row outgoing incoming hx
  have split : S (V N) (overlap N G H x) = S (V N) (fun y =>
      (if x=y then 0 else overlap N G H x y) + (if y ∈ [x] then r else 0)) := by
    refine S_eq fun y _ => ?_
    by_cases eq : x=y
    · subst y
      rw [if_pos rfl, if_pos (List.mem_singleton.mpr rfl),Nat.zero_add,overlap,both,
        List.filter_eq_self.mpr (by simp),outgoing x hx]
    · rw [if_neg eq,if_neg (show y ∉ [x] from fun e => eq (List.mem_singleton.mp e).symm),
        Nat.add_zero]
  have sub : [x] ⊆ V N := by simp [V,hx]
  rw [full,S_add,← S_sub (by simp) List.nodup_range sub (fun _ => r),S_const,
    List.length_singleton,Nat.one_mul] at split
  rw [Nat.mul_sub,Nat.mul_one]
  omega

/-- Total over ordered distinct pairs. -/
theorem mean_total
    (outgoing : ∀ x, x<N → (L N G H x).length=r)
    (incoming : ∀ z, z<N →
      ((V N).filter fun y => decide (z ∈ L N G H y)).length=r) :
    S (V N) (fun x => S (V N) (fun y => if x=y then 0 else overlap N G H x y)) =
      N*r*(r-1) := by
  conv => rhs; rw [Nat.mul_assoc,← show (V N).length=N from List.length_range, ← S_const]
  exact S_eq fun x hx => mean_row outgoing incoming (List.mem_range.mp hx)

end E552.Network
