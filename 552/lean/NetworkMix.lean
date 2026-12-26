import NetworkMean
import NetworkFactor

namespace E552.Network
open E552.Defect

variable {N x r k m c a : Nat} {G H : Rows}

private theorem scaled_dist {v w : Nat} (h : m*w ≤ (m+1)*v) :
    (m+1)*((v-w)+(w-v))+(m+1)*w ≤ (m+1)*v + 2*w := by
  by_cases e : w ≤ v
  · rw [Nat.sub_eq_zero_of_le e,Nat.add_zero (v-w),← Nat.mul_add,Nat.sub_add_cancel e]
    omega
  · have small := Nat.le_of_not_ge e
    rw [Nat.sub_eq_zero_of_le small,Nat.zero_add,Nat.mul_sub]
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
    omega

def distance (N : Nat) (G H : Rows) (r x : Nat) :=
  S (V N) fun y =>
    (N*overlap N G H x y-r*r)+(r*r-N*overlap N G H x y)

/-- The two-step out-and-back walk has common-neighbor multiplicities
as its unnormalized transition weights. The row sum is r². Dividing this
inequality by 2Nr² bounds total variation from uniform by 1/(m+1). -/
theorem mix_row
    (outgoing : ∀ x, x<k^2 → (L (k^2) G H x).length=r)
    (incoming : ∀ z, z<k^2 →
      ((V (k^2)).filter fun y => decide (z ∈ L (k^2) G H y)).length=r)
    (b : DirectedBound k c m G H) (rk : r ≤ k*c) (hx : x<k^2) :
    (m+1)*distance (k^2) G H r x ≤ 2*(k^2)*(r*r) := by
  let N := k^2
  let h := overlap N G H x
  have lower (y) (hy : y ∈ V N) : m*(r*r) ≤ (m+1)*(N*h y) := by
    by_cases eq : x=y
    · subst y
      have self : h x = r := by
        unfold h overlap both
        rw [List.filter_eq_self.mpr (by simp),outgoing x hx]
      have rn : r ≤ N := by
        rw [← outgoing x hx]
        exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq List.length_range)
      rw [self]
      exact Nat.mul_le_mul (Nat.le_succ m) (Nat.mul_le_mul_right _ rn)
    · have e := Nat.mul_le_mul rk rk
      rw [Nat.mul_mul_mul_comm] at e
      have w := b x hx y (List.mem_range.mp hy) eq
      rw [Nat.pow_two c] at w
      exact Nat.le_trans (Nat.mul_le_mul_left m e) (by
        rw [Nat.mul_left_comm m, Nat.mul_left_comm (m+1) N]
        rw [← Nat.pow_two k]
        exact Nat.mul_le_mul_left N w)
  have sum := S_le (C:=V N) (fun y hy => scaled_dist (lower y hy))
  have mass : S (V N) h = r*r := mass_row outgoing incoming hx
  rw [S_add,S_add,S_mul,S_const,S_mul,S_mul,S_const,mass,List.length_range] at sum
  rw [Nat.mul_left_comm N (m+1),Nat.mul_left_comm N 2] at sum
  rw [Nat.mul_assoc 2]
  exact Nat.le_of_add_le_add_right (Nat.le_trans sum
    (Nat.le_of_eq (Nat.add_comm _ _)))

theorem statistics
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (sh : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (ac : a<c) (ck : c+2≤k) (b : DirectedBound k c m G H) :
    let N := k^2
    let r := (c-a)*(k-a-1)
    0 < r ∧
    S (V N) (fun x => S (V N) (fun y => if x=y then 0 else overlap N G H x y)) =
      N*r*(r-1) ∧
    ∀ x, x<N → S (V N) (overlap N G H x) = r*r ∧
      (m+1)*distance N G H r x ≤ 2*N*(r*r) := by
  have eq : k-a=k-c+(c-a) := by omega
  have o := fun x hx => outdegree s u deg sh sub reg eq (x:=x) hx
  have i := fun x hx => indegree s u deg sh sub reg eq (x:=x) hx
  have rk : (c-a)*(k-a-1) ≤ k*c := by
    rw [Nat.mul_comm k c]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨Nat.mul_pos (by omega) (by omega),mean_total o i,fun _ hx =>
    ⟨mass_row o i hx,mix_row o i b rk hx⟩⟩

end E552.Network
