import Spec11Collision
import Spec11Local
import Spec11Bound
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

/-!
Uniform lower bound for the number of monochromatic ordered pairs
in every signing of the defect graph on a square order. In particular
the power of k is at least 7/4 at any fixed positive degree loss.
-/

private theorem big_case {N r q : Int} (hn : 0<N) (hr : 0<r)
    (large : N≤1300*q) :
    (N*N)*(N*N) ≤ 2000000000000000*r*((q*q)*(q*q)) := by
  have e := sq_le (square_nonnegative N) (sq_le (Int.le_of_lt hn) large)
  have p := Int.mul_le_mul_of_nonneg_right (show 1≤r by omega) (square_nonnegative (q*q))
  have z := square_nonnegative (q*q)
  grind only

theorem bound (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (hd : 2≤d)
    (hh : 2*((d : Int)-1) ≤ (n : Int)-d*d) (big : 4≤(n : Int)-d*d)
    (hs : (n : Int) ≤ ((n : Int)-d*d)*((n : Int)-d*d))
    (gap : ∀ m : Int, m%2=(d : Int)%2 → (n : Int)-d*d+2*(d-1) ≠ m*m)
    (h : Signing n f) (loc : ∀ x, x<n → 2*count n G f x ≤ r) :
    let N := (n : Int)
    let q := (mono n G f : Int)
    (N*N)*(N*N) ≤ 2000000000000000*r*((q*q)*(q*q)) := by
  have hr : 0<r := by unfold size at sz; omega
  have hn : 0<(n : Int) := by have := square_nonnegative d; omega
  intro N q
  by_cases small : 1300*q<N
  · have low : 500*(mono n G f : Int) < n := by unfold N q at small; omega
    obtain ⟨m,mp,ms,rr⟩ := rounding s u deg sz h hd hh big low
    have im := small_imbalance (d:=(d : Int)) (N:=(n : Int))
      (by omega) big (imbalance s u deg h) (by omega)
    have lo := least_gap s u deg h im rr (gap m mp)
    have hi := local_mass s u deg sz h hr loc mp
    have z := dz_bound s u deg sz h (by unfold size at sz; omega) hr hn
      (by omega) hs ms rr
    have hsq : (n : Int) ≤ r*r :=
      Int.le_trans hs (sq_le (by omega) (by unfold size at sz; omega))
    have hms : ab m*ab m ≤ 6*r := by rw [ab_sq]; exact ms
    have hp : 0 ≤ q := by unfold q; omega
    exact fourth hr hp small hms (combine_gap hn hr hsq hp (by unfold ab; omega) hms lo hi z)
  · exact big_case hn hr (by omega)

theorem every_cut {k : Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=d)
    (hd : 2≤d) (loss : d<k) (h : Signing (k^2) f) :
    let N := ((k^2 : Nat) : Int)
    let r := N-d*d+(d-1)
    let q := (mono (k^2) G f : Int)
    (N*N)*(N*N) ≤ 2000000000000000*r*((q*q)*(q*q)) := by
  intro N R q
  have nk : N=(k : Int)*k := by unfold N; rw [Nat.pow_two,Int.natCast_mul]
  have le : (d : Int)+1 ≤ (k : Int) := by omega
  have sq := Int.mul_le_mul le le (by omega) (by omega)
  rw [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at sq
  have hh : 2*((d : Int)-1)≤N-d*d := by omega
  have big : 4≤N-d*d := by omega
  have kk : (k : Int) ≤ N-d*d := by
    have sq' := Int.mul_le_mul_of_nonneg_left (show (d : Int) ≤ (k : Int)-1 by omega)
      (show 0≤(d : Int) by omega)
    have sq'' := Int.mul_le_mul_of_nonneg_left le (show 0≤(k : Int) by omega)
    rw [Int.mul_sub,Int.mul_one,Int.mul_comm (d : Int) (k : Int)] at sq'
    rw [Int.mul_add,Int.mul_one] at sq''
    omega
  have hs : N≤(N-d*d)*(N-d*d) := Int.le_trans (Int.le_of_eq nk) (sq_le (by omega) kk)
  have gap (m : Int) (mp : m%2=(d : Int)%2) : N-d*d+2*(d-1) ≠ m*m := by
    rw [nk]
    exact forbidden_square _ _ _ mp
  have sz : size (k^2) d R := rfl
  obtain ⟨g,hg,leq,loc⟩ := locally_optimal s u deg sz h
  have one := bound s u deg sz hd hh big hs gap hg loc
  have pos : 0≤2000000000000000*R := by unfold R; omega
  have up := sq_le (show 0≤(mono (k^2) G g : Int) by omega)
    (show (mono (k^2) G g : Int) ≤ q by unfold q; omega)
  exact Int.le_trans one (Int.mul_le_mul_of_nonneg_left
    (sq_le (square_nonnegative _) up) pos)

#print axioms every_cut

end E552.Cut11
