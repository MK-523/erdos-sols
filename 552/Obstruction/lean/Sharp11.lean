import Geom11Ambient
import Geom11Universal

namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c m L : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

private theorem cheap (p : Plane q I) (a : Scale q h b t F L)
    (mp : 0<m) (big : (48*m)^2≤h)
    (np : A.Nodup) (len : A.length=h) (nk : C.Nodup) (lk : C.length≤2*h) :
    m*(3*h+S C (wt I A)) ≤ t := by
  have z := weight_bound (F:=2*h) (t:=48*m) (w:=fun _ => 1) p np nk (fun _ _ => by omega)
    (by rw [S_const,Nat.mul_one,len]; omega) lk
  simp only [S_const,Nat.mul_one] at z
  change 48*m*S C (wt I A) ≤ _ at z
  rw [Nat.pow_two] at big
  have e := Nat.mul_le_mul_left (2*h) big
  have below : 48*m≤h := by
    have e' := Nat.mul_le_mul_left (48*m) (show 1≤48*m by omega)
    rw [Nat.mul_one] at e'
    omega
  have lower := Nat.mul_le_mul_right h below
  rw [Nat.mul_assoc 48] at lower
  rw [Nat.mul_mul_mul_comm 2 h 2 h,Nat.mul_assoc 48, Nat.mul_assoc (2*h)] at z
  rw [Nat.mul_assoc 2 h h] at e
  rw [Nat.mul_add,Nat.mul_left_comm m 3]
  have := a.gap
  omega

private theorem sharp_arith {w z : Nat} (a : Scale q h b t F L)
    (low : h*b ≤ z + L*(h*h) + L*(h*L) + (q+1)*w)
    (top : z + t*(q+1) ≤ F + h*(q+b)) (cap : m*(3*h+w)≤t) :
    (m-1)*(t*(q+1)) ≤ m*F := by
  have st := a.stack
  have high := a.large
  have sp := Nat.mul_le_mul_left h (show q≤q+1 by omega)
  have ll := Nat.mul_le_mul_left h (show L*L≤q by omega)
  have lf := Nat.mul_le_mul_left L st
  have lh := Nat.mul_le_mul_right (L*L) (show 1≤h by have := a.hmin; omega)
  rw [Nat.one_mul] at lh
  rw [Nat.mul_left_comm L h L] at low
  rw [Nat.mul_add h q b] at top
  have small : t*(q+1)≤F+(3*h+w)*(q+1) := by
    rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_comm w]
    omega
  have small' := Nat.mul_le_mul_left m small
  have cap' := Nat.mul_le_mul_right (q+1) cap
  rw [Nat.mul_add m F] at small'
  rw [Nat.mul_assoc] at cap'
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem sharp_obstruction (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) (mp : 0<m) (big : (48*m)^2≤h) :
    (m-1)*(t*(q+1)) ≤ m*F := by
  have lk := peak_upper p.dual r s v u a
  have np : ((peaks L I B X D).take h).Nodup := (nPeak s).take
  have len : ((peaks L I B X D).take h).length=h := by
    simp [Nat.min_eq_left (peak_lower p s r u v a)]
  exact sharp_arith a (gain p s r u v a) (total_weight p s r u a.shift)
    (cheap p a mp big np len (nPeak r) lk)

end Square.Geom
#print axioms Square.Geom.sharp_obstruction
