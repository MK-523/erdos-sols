import PosSpec

namespace E552.PosSpec
open E552.Defect

private theorem mod4 (x : Int) : (x*x)%4 = x%2 := by
  rw [Int.mul_emod]
  have e : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases e with h|h|h|h <;> rw [h] <;> omega

/-- For a square order, K never equals the square of an integer
    having the parity of d. -/
theorem forbidden_square (k d x : Int) (same : x%2 = d%2) :
    k*k-d*d+2*(d-1) ≠ x*x := by
  have h1 := mod4 k
  have h2 := mod4 d
  have h3 := mod4 x
  omega

private theorem nearest {K d : Int} (lo : 4 ≤ K)
    (notSquare : ∀ x : Int, x%2 = d%2 → K ≠ x*x) :
    ∃ r : Int, 2 ≤ r ∧ r%2 ≠ d%2 ∧
      (r-1)*(r-1) < K ∧ K < (r+1)*(r+1) := by
  let P := fun m : Nat => (m : Int)%2 = d%2 ∧ K < (m : Int)*m
  have existsP : ∃ m, P m := by
    let m := 2*K.toNat + (d%2).toNat
    have a : K < (m : Int) := by unfold m; omega
    have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (m : Int) by omega)
      (show 0 ≤ (m : Int) by omega)
    rw [Int.mul_one] at b
    refine ⟨m,?_⟩
    exact ⟨by unfold m; omega,by omega⟩
  have least : ∀ m, P m → ∃ a, P a ∧ ∀ b, b < a → ¬ P b := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases e : ∃ b, b < m ∧ P b
      · obtain ⟨b,lt,hb⟩ := e
        exact ih b lt hb
      exact ⟨m,hm,fun b lt hb => e ⟨b,lt,hb⟩⟩
  obtain ⟨m,hm⟩ := existsP
  obtain ⟨a,⟨par,top⟩,min⟩ := least m hm
  have a3 : 3 ≤ a := by
    apply Nat.le_of_not_lt
    intro e
    have b := Int.mul_le_mul (show (a : Int) ≤ 2 by omega)
      (show (a : Int) ≤ 2 by omega) (by omega) (by omega)
    omega
  refine ⟨(a : Int)-1,by omega,by omega,?_,by rw [Int.sub_add_cancel]; exact top⟩
  have ne := notSquare ((a : Int)-1-1) (by omega)
  have e := min (a-2) (by omega)
  unfold P at e
  rw [show ((a-2 : Nat) : Int) = (a : Int)-1-1 by omega] at e
  omega

private theorem distortion {K N r M : Int} (hr : 2 ≤ r)
    (hm : 0 ≤ M)
    (low : (r-1)*(r-1) < K) (hi : K < (r+1)*(r+1))
    (gap : 2*r*M ≤ (K+r*r-1)*N) :
    (4*r-1)*(N*N) ≤ 4*r*r*(K*N*N-M*M) := by
  have d := Int.mul_le_mul gap gap
    (show 0 ≤ 2*r*M from Int.mul_nonneg (by omega) hm)
    (Int.le_trans (Int.mul_nonneg (by omega) hm) gap)
  have p : 0 ≤ (K-(r-1)*(r-1)-1)*((r+1)*(r+1)-K-1) := Int.mul_nonneg (by omega) (by omega)
  have mult := Int.mul_nonneg p (square_nonnegative N)
  have e :
      4*r*r*(K*N*N-M*M) - (4*r-1)*(N*N) =
      ((K+r*r-1)*N*((K+r*r-1)*N) - 2*r*M*(2*r*M)) +
      (K-(r-1)*(r-1)-1)*((r+1)*(r+1)-K-1)*(N*N) := by grind only
  omega

private theorem scale_bound {K H N r M m q : Int} (hr : 2 ≤ r)
    (pos : 0 < N) (hh : 4 ≤ H) (hk : 4 ≤ K) (maxk : K ≤ 2*H)
    (hm : 0 ≤ M) (small : m*m ≤ q)
    (low : (r-1)*(r-1) < K) (hi : K < (r+1)*(r+1))
    (gap : 2*r*M + N ≤ K*N+m*m-2*q+N*(r*r))
    (var : H*(K*N*N-M*M)+((K+H)*(K+H)-K*N)*(m*m) ≤ 2*(K+H)*N*q) :
    N ≤ 10*r*q := by
  have mm := square_nonnegative m
  have hq : 0 ≤ q := Int.le_trans mm small
  have hN : 0 ≤ N := Int.le_of_lt pos
  have hH : 0 ≤ H := by omega
  have hK : 0 ≤ K := by omega
  have gap' : 2*r*M ≤ (K+r*r-1)*N := by
    rw [Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_comm (r*r)]
    omega
  have bound := distortion hr hm low hi gap'
  have b : H*(K*N*N-M*M) ≤ 8*H*(N*q) := by
    have e := Int.mul_le_mul_of_nonneg_left small (Int.mul_nonneg hK hN)
    have h := Int.mul_nonneg (Int.mul_nonneg (Int.add_nonneg hK hH)
      (Int.add_nonneg hK hH)) mm
    rw [Int.sub_mul] at var
    have form : (3*K+2*H)*(N*q) = 2*(K+H)*N*q + K*N*q := by grind only
    have cap := Int.mul_le_mul_of_nonneg_right (show 3*K+2*H ≤ 8*H by omega)
      (Int.mul_nonneg hN hq)
    rw [form] at cap
    omega
  have e := Int.mul_le_mul_of_nonneg_left bound hH
  have h := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ 4*r*r by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by decide) (square_nonnegative r))
  rw [Int.mul_left_comm H (4*r*r)] at e
  have g := Int.le_trans e h
  have fact : 0 < H*N := Int.mul_pos (by omega) pos
  have cap : (4*r-1)*N ≤ 32*r*r*q := by
    apply Int.le_of_mul_le_mul_left _ fact
    rw [show H*N*((4*r-1)*N) = H*((4*r-1)*(N*N)) by ac_rfl,
      show H*N*(32*r*r*q) = 4*r*r*(8*H*(N*q)) by grind only]
    exact g
  have top : 32*r*r*q ≤ (4*r-1)*(10*r*q) := by
    have a := Int.mul_le_mul_of_nonneg_right (show 32*r ≤ (4*r-1)*10 by omega)
      (Int.mul_nonneg (show 0 ≤ r by omega) hq)
    rw [Int.mul_assoc (32*r),Int.mul_assoc 10,← Int.mul_assoc (4*r-1) 10]
    exact a
  exact Int.le_of_mul_le_mul_left (Int.le_trans cap top) (by omega)

/-- Every two-coloring of the defect graph has many monochromatic edges.
Here q is the number of directed monochromatic edges. In particular a fixed
positive degree loss k−d forces q to grow at least on the scale k^(3/2). -/
theorem every_square {k d : Nat} {G : Rows} {f : Nat → Int}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = d) (hd : 2 ≤ d) (loss : d < k)
    (h : Signing (k^2) f) :
    let N := ((k^2 : Nat) : Int)
    let K := N - d*d + 2*(d-1)
    let q := (mono (k^2) G f : Int)
    N*N ≤ 200*K*(q*q) := by
  let n := k^2
  let N := (n : Int)
  let H := N-d*d
  let K := H + 2*(d-1)
  let M := Z (V n) (mag (A G f))
  let q := (mono n G f : Int)
  change N*N ≤ 200*K*(q*q)
  have nk : N = (k : Int)*k := by unfold N n; rw [Nat.pow_two,Int.natCast_mul]
  have le : (d : Int)+1 ≤ (k : Int) := by omega
  have sq := Int.mul_le_mul le le (by omega) (by omega)
  rw [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,← nk] at sq
  have hH : 4 ≤ H := by unfold H; omega
  have hK : 4 ≤ K := by unfold K; omega
  have small : K ≤ 2*H := by unfold K H; omega
  have pos : 0 < N := by have := square_nonnegative d; unfold H at hH; omega
  obtain ⟨r,hr,par,lo,hi⟩ := nearest (d:=(d : Int)) hK (by
    intro x eq
    unfold K H
    rw [nk]
    exact forbidden_square k d x eq)
  have nm : 0 ≤ M := by
    have e : Z (V n) (fun _ => 0) = 0 := by rw [zconst,Int.mul_zero]
    rw [← e]
    refine zle fun x _ => ?_
    unfold mag
    omega
  have estimate : N ≤ 10*r*q := by
    by_cases low : q < N
    · have e := sign_energy s u deg h
      have pair := mag_bound s u deg (A G f)
      rw [mass s deg] at pair
      have cc := cauchy n (A G (mag (A G f)))
      rw [mass s deg] at cc
      have rr := residual s deg h K
      have gap := parity_gap s deg h par
      rw [e] at gap
      have abs := small_imbalance (by omega : 1 ≤ (d : Int)) hH (imbalance s u deg h) low
      exact scale_bound hr pos hH hK small nm abs lo hi gap
        (variance_bound pos e pair cc rr)
    · have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 10*r by omega)
        (show 0 ≤ q by omega)
      rw [Int.one_mul] at a
      omega
  have root : r*r ≤ 2*K := by
    have p := square_nonnegative (r-2)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at p lo
    omega
  have e := Int.mul_le_mul estimate estimate (by omega) (by omega)
  have g := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left root
      (by decide : (0 : Int) ≤ 100)) (square_nonnegative q)
  rw [show 10*r*q*(10*r*q) = 100*(r*r)*(q*q) by grind only] at e
  rw [show 200*K = 100*(2*K) by grind only]
  exact Int.le_trans e g

#print axioms every_square
end E552.PosSpec
