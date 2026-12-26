import PosSpecSign
import PosSpecArith

namespace E552.PosSpec
open E552.Defect

variable {n k d : Nat} {G : Rows} {f : Nat → Int}

/-- The large imbalance case is already expensive on a regular graph. -/
theorem small_imbalance {N d m q : Int}
    (hd : 1 ≤ d) (hh : 4 ≤ N-d*d)
    (bound : (N-d*d+(d-1))*(m.natAbs : Int) ≤ q)
    (low : q < N) : m*m ≤ q := by
  let δ := N-d*d+(d-1)
  have h : 0 ≤ δ := by unfold δ; omega
  have h' : N ≤ δ*δ := by
    have big := Int.mul_le_mul_of_nonneg_left (show 2 ≤ δ+d by unfold δ; omega)
      (show 0 ≤ δ-d by unfold δ; omega)
    rw [show (δ-d)*(δ+d) = δ*δ - d*d by grind only] at big
    have e : δ-d=N-d*d-1 := by unfold δ; omega
    rw [e] at big
    omega
  change δ*(m.natAbs : Int) ≤ q at bound
  have cap : (m.natAbs : Int) ≤ δ := by
    apply Int.le_of_not_gt
    intro e
    have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt e) h
    omega
  rw [← Int.natAbs_mul_self,Int.natCast_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right cap (by omega)) bound

/-- If the missing parity value r has square N−(d−1)², every two-coloring of
the defect graph leaves at least N/10 directed monochromatic edges. -/
theorem anti_bipartite (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (hd : 1 ≤ d)
    (hh : 4 ≤ (n : Int)-d*d) (slack : 2*((d : Int)-1) ≤ (n : Int)-d*d)
    {r : Int} (hr : 0 ≤ r)
    (rsq : r*r = (n : Int) - (d-1)*(d-1))
    (par : r%2 ≠ (d : Int)%2) (h : Signing n f) : n ≤ 10*mono n G f := by
  let N := (n : Int)
  let H := N-d*d
  let K := H + 2*(d-1)
  let m := Z (V n) f
  let M := Z (V n) (mag (A G f))
  let q := (mono n G f : Int)
  have pos : 0 < N := by
    have := square_nonnegative d
    unfold N
    omega
  have hH : 4 ≤ H := hh
  have hK : 4 ≤ K := by unfold K; omega
  have small : K ≤ 2*H := by unfold K H N; omega
  have sq : r*r = K+1 := by
    unfold K H N
    rw [rsq]
    grind only
  have nm : 0 ≤ M := by
    have e : Z (V n) (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
    rw [← e]
    refine zle fun x _ => ?_
    unfold mag
    omega
  suffices N ≤ 10*q by unfold N q at this; omega
  by_cases low : q < N
  · have e := sign_energy s u deg h
    have pair := mag_bound s u deg (A G f)
    rw [mass s deg] at pair
    have cc := cauchy n (A G (mag (A G f)))
    rw [mass s deg] at cc
    have rr := residual s deg h K
    have gap := parity_gap s deg h par
    rw [e] at gap
    have abs := small_imbalance (by omega : 1 ≤ (d : Int)) hh
      (imbalance s u deg h) low
    exact arithmetic pos (by omega : 0 < H) hK small abs nm hr sq gap
      (variance_bound pos e pair cc rr)
  · omega



/-- Roots on which the parity gap is centered at an integer. -/
def roots (c j : Nat) := (c+1)*(2*j*(j+1)+1)

theorem roots_large (c j : Nat) : j + c + 1 ≤ roots c j := by
  have h := Nat.mul_le_mul_left (2*j) (show 1 ≤ j+1 by omega)
  rw [Nat.mul_one] at h
  have h' := Nat.mul_le_mul_right (2*j*(j+1)) (show 1 ≤ c+1 by omega)
  rw [Nat.one_mul] at h'
  rw [roots,Nat.mul_add,Nat.mul_one]
  omega

/-- For every fixed positive odd loss c, this gives arbitrarily large k
at which at least k²/20 undirected defect edges must be monochromatic. -/
theorem positive_loss {c j : Nat} (odd : c%2 = 1) (hj : 0 < j)
    (root : k = roots c j) (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-c) (h : Signing (k^2) f) :
    k^2 ≤ 10 * mono (k^2) G f := by
  let d := k-c
  let r := (c+1)*(2*j+1)
  have lower := roots_large c j
  have db : 2 ≤ d := by unfold d; omega
  have ck : (k : Int) = (d : Int) + c := by unfold d; omega
  have le : (d : Int)+1 ≤ (k : Int) := by omega
  have hsq := Int.mul_le_mul le le (by omega) (by omega)
  rw [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at hsq
  have hh : 2*(d : Int) + 1 ≤ ((k^2 : Nat) : Int) - (d : Int)*d := by
    rw [Nat.pow_two,Int.natCast_mul]
    omega
  have even (v : Nat) : ((c+1)*v)%2=0 := by
    rw [Nat.mul_mod,show (c+1)%2=0 by omega]
    simp
  have low : k%2=0 := by rw [root,roots]; exact even _
  have pr : (r : Int)%2 ≠ (d : Int)%2 := by
    have e : r%2 = 0 := even _
    unfold d
    omega
  apply anti_bipartite (d:=d) s u deg (by omega) (by omega) (by omega)
    (show (0 : Int) ≤ r by omega) _ pr h
  have de : (d : Int) = (k : Int) - c := by omega
  rw [Nat.pow_two,de]
  unfold r
  rw [root,roots]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind only

#print axioms anti_bipartite
#print axioms positive_loss
end E552.PosSpec
