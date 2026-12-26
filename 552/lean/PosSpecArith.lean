import Init

namespace E552.PosSpec

/-- Combine the two quadratic forms and the residual bound. -/
theorem variance_bound {N d E M m q P Q : Int} (pos : 0 < N)
    (energy : E = (N-d*d+2*(d-1))*N + m*m - 2*q)
    (sum : P + Q ≤ 2*(d-1)*E + (d*m)*(d*m) + M*M)
    (cauchy : (d*M)*(d*M) ≤ N*Q)
    (resid : (d*d-(N-d*d+2*(d-1)))*(d*d-(N-d*d+2*(d-1)))*(m*m) ≤
      N*(P - 2*(N-d*d+2*(d-1))*E + (N-d*d+2*(d-1))*(N-d*d+2*(d-1))*N)) :
    let H := N-d*d
    let K := H+2*(d-1)
    H*(K*N*N-M*M) + ((K+H)*(K+H)-K*N)*(m*m) ≤ 2*(K+H)*N*q := by
  let H := N-d*d
  let K := H+2*(d-1)
  have h := Int.mul_le_mul_of_nonneg_left sum (Int.le_of_lt pos)
  have identity :
      N*(2*(d-1)*E + (d*m)*(d*m) + M*M) - N*(P+Q) +
      (N*Q-(d*M)*(d*M)) +
      (N*(P - 2*K*E + K*K*N)-(d*d-K)*(d*d-K)*(m*m)) =
      2*(K+H)*N*q-(H*(K*N*N-M*M)+((K+H)*(K+H)-K*N)*(m*m)) := by
    unfold K H
    rw [energy]
    grind only
  change (d*d-K)*(d*d-K)*(m*m) ≤ N*(P - 2*K*E+K*K*N) at resid
  change H*(K*N*N-M*M)+((K+H)*(K+H)-K*N)*(m*m) ≤ 2*(K+H)*N*q
  omega

private theorem times_square {a b : Int} (nonneg : 0 ≤ a) (le : a ≤ b) :
    a*a ≤ b*b := Int.mul_le_mul le le nonneg (Int.le_trans nonneg le)

/-- At a missing parity value r with r²=K+1, pointwise integrality
    is incompatible with near equality in the quadratic bounds. -/
theorem arithmetic {N H K m M q r : Int}
    (hn : 0 < N) (hh : 0 < H) (hk : 4 ≤ K) (maxk : K ≤ 2*H)
    (small : m*m ≤ q) (hm : 0 ≤ M) (hr : 0 ≤ r)
    (rsq : r*r = K+1)
    (gap : 2*r*M + N ≤ K*N+m*m-2*q+N*(r*r))
    (var : H*(K*N*N-M*M)+((K+H)*(K+H)-K*N)*(m*m) ≤ 2*(K+H)*N*q) :
    N ≤ 10*q := by
  have mm : 0 ≤ m*m := by rw [← Int.natAbs_mul_self]; omega
  have hq : 0 ≤ q := Int.le_trans mm small
  have hN : 0 ≤ N := Int.le_of_lt hn
  have hH : 0 ≤ H := Int.le_of_lt hh
  have hK : 0 ≤ K := by omega
  have rm : r*M ≤ K*N := by
    rw [rsq,Int.mul_add N K,Int.mul_one,Int.mul_comm N K,Int.mul_assoc 2] at gap
    omega
  have kap : (K+1)*(M*M) ≤ K*(K*N*N) := by
    have e := times_square (Int.mul_nonneg hr hm) rm
    rw [show r*M*(r*M) = r*r*(M*M) by ac_rfl,rsq,
      show K*N*(K*N) = K*(K*N*N) by ac_rfl] at e
    exact e
  have b : H*(K*N*N-M*M) ≤ (3*K+2*H)*N*q := by
    have e := Int.mul_le_mul_of_nonneg_left small (Int.mul_nonneg hK hN)
    have h := Int.mul_nonneg (Int.mul_nonneg (Int.add_nonneg hK hH)
      (Int.add_nonneg hK hH)) mm
    rw [Int.sub_mul] at var
    have form : (3*K+2*H)*N*q = 2*(K+H)*N*q + K*N*q := by grind only
    rw [form]
    omega
  have c : H*(K*N*N) ≤ (K+1)*((3*K+2*H)*N*q) := by
    have e := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ K+1 by omega)
    have h := Int.mul_le_mul_of_nonneg_left kap hH
    have form : (K+1)*(H*(K*N*N-M*M)) =
        H*(K*N*N) + (H*(K*(K*N*N)) - H*((K+1)*(M*M))) := by grind only
    rw [form] at e
    omega
  have ratio : (K+1)*(3*K+2*H) ≤ 10*H*K := by
    have e := Int.mul_le_mul_of_nonneg_left (show 3*K+2*H ≤ 8*H by omega)
      (show 0 ≤ K+1 by omega)
    have h := Int.mul_le_mul_of_nonneg_left hk hH
    have form : (K+1)*(8*H) = 10*H*K - 2*(H*K-H*4) := by grind only
    rw [form] at e
    omega
  have positive : 0 < H*K*N := Int.mul_pos (Int.mul_pos hh (by omega)) hn
  apply Int.le_of_mul_le_mul_left _ positive
  have e := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right ratio hN) hq
  rw [← Int.mul_assoc (K+1),← Int.mul_assoc (K+1)] at c
  rw [show H*K*N*N = H*(K*N*N) by ac_rfl,
    show H*K*N*(10*q) = 10*H*K*N*q by ac_rfl]
  exact Int.le_trans c e

end E552.PosSpec
