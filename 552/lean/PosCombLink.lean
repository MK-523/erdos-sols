import PosComb

namespace E552.PosComb
open E552.Defect

variable {N d D h : Nat} {G : Rows} {A B : List Nat}

private theorem product {a b : Nat} (size : a+b+h=N) (eq : N=d*d+D)
    (la : a+d ≤ d*d) (lb : b+d ≤ d*d) :
    (D+d-h)*(d*(d-1)) ≤ a*b := by
  let m := D+d-h
  by_cases e : m = 0
  · change m*_ ≤ _
    rw [e, Nat.zero_mul]
    exact Nat.zero_le _
  have ma : m ≤ a := by dsimp [m]; omega
  have mb : m ≤ b := by dsimp [m]; omega
  have h1 := (rectangle ma mb).1
  have h2 : a+b = m+d*(d-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    dsimp [m] at *
    omega
  change m*_ ≤ _
  rw [Nat.mul_comm a m,Nat.add_comm (m*b),← Nat.mul_add,h2,Nat.mul_add] at h1
  exact Nat.le_of_add_le_add_left h1

/-- If h vertices separate two nonempty sides in the defect graph,
then h must satisfy this quadratic inequality. The defect degree is D+d−1. -/
theorem connectivity (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d) (eq : N = d*d+D)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated G A B) (size : A.length+B.length+h = N)
    (pa : 0 < A.length) (pb : 0 < B.length) :
    4*D*((D+d-h)*(d*(d-1))) ≤ N*h*(d-1)+D*h*h := by
  have la := side_bound s u deg bb na ba sep.symm pb
  have lb := side_bound s u deg ba nb bb sep pa
  have p := Nat.mul_le_mul_left (4*D) (product size eq la lb)
  rw [← Nat.mul_assoc (4*D) A.length] at p
  exact Nat.le_trans p (separator s u deg eq na ba nb bb sep size)

/-- Explicit linear lower bound. For N = (d+c)² and fixed c > 0,
the resulting ratio to the defect degree tends to 8c/(8c+1). -/
theorem linear (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d) (eq : N = d*d+D)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated G A B) (size : A.length+B.length+h = N)
    (pa : 0 < A.length) (pb : 0 < B.length) :
    (4*D*(d*(d-1)))*(D+d) ≤ (4*D*(d*(d-1))+N*(d-1)+D*(D+d))*h := by
  by_cases big : D+d ≤ h
  · exact Nat.mul_le_mul (by omega) big
  have t := connectivity s u deg eq na ba nb bb sep size pa pb
  calc
    _ = (4*D*(d*(d-1)))*((D+d-h)+h) := by rw [Nat.sub_add_cancel (by omega)]
    _ = 4*D*((D+d-h)*(d*(d-1)))+(4*D*(d*(d-1)))*h := by
      rw [Nat.mul_add (4*D*(d*(d-1))), Nat.mul_assoc (4*D), Nat.mul_comm (d*(d-1))]
    _ ≤ N*h*(d-1)+D*h*h+(4*D*(d*(d-1)))*h := Nat.add_le_add_right t _
    _ ≤ N*h*(d-1)+D*(D+d)*h+(4*D*(d*(d-1)))*h :=
      Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right h (Nat.mul_le_mul_left D (by omega))) _) _
    _ = _ := by rw [Nat.add_mul,Nat.add_mul]; ac_rfl

end E552.PosComb
