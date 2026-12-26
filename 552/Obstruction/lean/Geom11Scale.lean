import Geom11Count
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

variable {L : Nat}

/-- Parameter conditions isolate the polynomial threshold. -/
structure Scale (q h b t F L : Nat) : Prop where
  hmin : 4096≤h
  gap : h*h ≤ 4*t
  tmax : t≤h*h
  shift : b+t=h*(q+1)
  window : 8*h*(h*h)=L
  large : 8*(L*L)≤q
  few : F ≤ (h*h)*(q+1)

theorem Scale.square (v : Scale q h b t F L) : 4096*h≤h*h := Nat.mul_le_mul_right h v.hmin

theorem Scale.stack (v : Scale q h b t F L) : h*h≤L := by
  have e := Nat.mul_le_mul_right (h*h) (show 1≤8*h by have := v.hmin; omega)
  rw [Nat.one_mul,v.window] at e
  exact e

theorem Scale.split (v : Scale q h b t F L) {n r : Nat}
    (tot : n+r=q+1) (bound : n*r ≤ n*(h*h+h)+(h+1)*F) (hi : L<r) : n≤L := by
  have hh := v.hmin
  have st := v.stack
  have sq := v.square
  have cap := Nat.mul_le_mul_right L (show 1≤L by omega)
  rw [Nat.one_mul] at cap
  have big := v.large
  have err : 4*((h+1)*F) ≤ L*(q+1) := by
    have a := Nat.mul_le_mul_left (4*(h+1)) v.few
    have b' := Nat.mul_le_mul_right ((h*h)*(q+1)) (show 4*(h+1)≤8*h by omega)
    rw [Nat.mul_assoc 4] at a
    rw [← Nat.mul_assoc (8*h),v.window] at b'
    exact Nat.le_trans a b'
  have m : 2*(h*h+h) ≤ L := by
    have e := Nat.mul_le_mul_right (h*h) (show 4≤8*h by omega)
    rw [v.window] at e
    omega
  by_cases hn : 2*n≤q+1
  · have l : q+1 ≤ 4*(r-(h*h+h)) := by omega
    have lt := Nat.mul_le_mul_left n l
    rw [Nat.mul_left_comm n 4,Nat.mul_sub] at lt
    have e : n*(q+1) ≤ L*(q+1) := by omega
    exact Nat.le_of_mul_le_mul_right e (by omega)
  · have l : L ≤ 2*(r-(h*h+h)) := by omega
    have lt := Nat.mul_le_mul_left n l
    rw [Nat.mul_left_comm n 2,Nat.mul_sub] at lt
    have b' := Nat.mul_lt_mul_of_pos_left (show q+1<2*n by omega) (show 0<L by omega)
    rw [Nat.mul_left_comm L 2,Nat.mul_comm L n] at b'
    omega

theorem Scale.packed (v : Scale q h b t F L) {r : Nat}
    (cnt : r≤2*h) (ins : q+1 ≤ L+r) : False := by
  have := v.hmin
  have := v.large
  have := v.stack
  have := v.square
  have aux := Nat.mul_le_mul_left L (show 1≤L by omega)
  rw [Nat.mul_one] at aux
  omega

theorem Scale.upper (v : Scale q h b t F L)
    (ineq : 2*h*(q+1-L) ≤ b+(2*h)*(2*h)) : False := by
  have a := v.hmin
  have d := v.stack
  have e := v.square
  have u := Nat.mul_le_mul_right L (show 1≤L by omega)
  rw [Nat.one_mul] at u
  have g := v.large
  have f := Nat.mul_lt_mul_of_pos_left (show 2*L+4*h<q+1 by omega) (show 0<h by omega)
  rw [Nat.mul_add,Nat.mul_left_comm h 2,Nat.mul_left_comm h 4] at f
  have w := v.shift
  rw [Nat.mul_assoc 2 h,Nat.mul_sub,Nat.mul_mul_mul_comm 2 h 2 h] at ineq
  omega

theorem Scale.lower (v : Scale q h b t F L) {m n : Nat}
    (small : m≤2*h) (cnt : n*q≤2*(L*F))
    (ineq : b≤(h-1)*(q+1)+m+n) : False := by
  have a := v.hmin
  have d := v.stack
  have e := v.square
  have u := Nat.mul_le_mul_right L (show 1≤L by omega)
  rw [Nat.one_mul] at u
  have g := v.large
  have f := Nat.mul_le_mul_left L v.few
  have fl := Nat.mul_le_mul_left L d
  rw [← Nat.mul_assoc L] at f
  have bound := Nat.mul_le_mul fl (show q+1≤2*q by omega)
  rw [Nat.mul_left_comm _ 2] at bound
  have z : n*q≤(4*(L*L))*q := by rw [Nat.mul_assoc 4]; omega
  have zz := Nat.le_of_mul_le_mul_right z (show 0<q by omega)
  have one := Nat.mul_le_mul_right (q+1) (show 1≤h by omega)
  rw [Nat.one_mul] at one
  rw [Nat.sub_mul,Nat.one_mul] at ineq
  have := v.shift
  have := v.tmax
  omega

end Square.Geom
