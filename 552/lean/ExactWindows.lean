import Windows
import FullPairs
import TriCount

namespace E552.Gap

theorem exact_at_one_mod_three {q : Nat} (q2 : 2 ≤ q) (mod3 : q%3 = 1)
    (lower : ¬ Forces ((q-1)^2+(q-1)) ((q-1)^2)) :
    RamseyEq ((q-1)^2) ((q-1)^2+q) := by
  apply sandwich
  · rw [show (q-1)^2+q-1 = (q-1)^2+(q-1) by omega]
    exact Classical.byContradiction fun no => lower (forces_iff.mpr no)
  · rintro ⟨G,h⟩
    obtain ⟨reg,com⟩ := full_pairs h rfl q2
    have dv := tri_div h.toSimple h.unique reg com
    have mm : (q-1)%3 = 0 := by omega
    have ms : (q-1)^2%3 = 0 := by rw [Nat.pow_mod, mm]
    have ms' : ((q-1)^2+q)%3 = 1 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod,mod3,ms'] at dv
    contradiction

theorem power_congruence (s : Nat) : size (s+1) % 3 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h : size (s+1+1) = (size (s+1))^2 := by
      unfold size
      rw [Nat.pow_succ 2 (s+1),Nat.pow_mul]
    rw [h,Nat.pow_mod,ih]

theorem exact_tower (r : Nat) (hr : 0 < r) :
    RamseyEq ((size r-1)^2) ((size r-1)^2+size r) := by
  have big : 4 ≤ size r :=
    Nat.pow_le_pow_right (n:=2) (i:=2) (by decide)
      (Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hr)
  apply exact_at_one_mod_three (by omega)
  · cases r with
    | zero => omega
    | succ s => exact power_congruence s
  · exact tower_lower r 0 (by simp; omega)

/-- Arbitrary widths and arbitrarily large indices, all offsets at once. -/
theorem exact_windows (L w : Nat) :
    ∃ r t : Nat, L < r ∧ 0 < t ∧
      ∀ n : Nat, let q := 2^(2^(r+t*n))
      RamseyEq ((q-1)^2) ((q-1)^2+q) ∧
      (∀ i, 0 < i → i ≤ w+1 → ¬ IsPrimePower (q-i)) ∧
      (∀ c, c ≤ w → let k := q-(c+1)
        c < k ∧ (∀ x, k ≤ x → x ≤ k+c → ¬ IsPrimePower x) ∧
        ¬ Forces (k^2+(k-c)) (k^2)) := by
  obtain ⟨r,t,h,hp,ht⟩ := every_offset L w
  exact ⟨r,t,h,hp,fun n => ⟨exact_tower (r+t*n) (by omega),ht n⟩⟩

#print axioms E552.Gap.exact_tower
#print axioms E552.Gap.exact_windows
#check E552.Gap.exact_windows
end E552.Gap
