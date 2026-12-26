import Geom11Mix
import Geom11Num
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


private theorem window (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k) (hq : k≤q)
    (high : q≤(k-c-2)^2) (far : k+10000*k≤10000*q) :
    ∃ t : Nat, q≤t*t ∧ 0<t ∧
    4*(k*k)+(4*t+1)*(q+1)<4*(k-c)*(q+1) := by
  have e1 := Nat.mul_le_mul_right c hc
  have e2 := Nat.mul_le_mul_right (c*c) hc
  have kp : 0<k*k := Nat.mul_pos (by omega) (by omega)
  suffices ex : ∃ t : Nat, q≤t*t ∧ 0<t ∧ 4*t+1≤4*(k-c) ∧
      4*(k*k)<(4*(k-c)-(4*t+1))*(q+1) by
    obtain ⟨t,lo,pos,_,lt⟩ := ex
    rw [Nat.sub_mul] at lt
    exact ⟨t,lo,pos,by omega⟩
  by_cases early : q≤2*k
  · let t := k/100000
    have kt : 300000≤t ∧ k≤100001*t ∧ 100000*t≤k := by unfold t; omega
    have top := Nat.mul_le_mul_left t kt.1
    rw [Nat.mul_comm t 300000] at top
    have a := Nat.mul_le_mul (show 10001*k≤10000*(q+1) by omega)
      (show 199990*k≤50000*(4*(k-c)-(4*t+1)) by omega)
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 10000,Nat.mul_comm (q+1)] at a
    exact ⟨t,by omega,by omega,by omega,by omega⟩
  by_cases next : 16*q≤k*k
  · let t := k/3
    have kt : 1000≤t ∧ k≤4*t ∧ 3*t≤k := by unfold t; omega
    have top := Nat.mul_le_mul (show k≤4*t by omega) (show k≤4*t by omega)
    rw [Nat.mul_mul_mul_comm] at top
    have a := Nat.mul_le_mul (show 12*k≤5*(4*(k-c)-(4*t+1)) by omega)
      (show 2*k≤q+1 by omega)
    rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 5] at a
    exact ⟨t,by omega,by omega,by omega,by omega⟩
  by_cases middle : 4*q≤3*(k*k)
  · let t := (9*k)/10
    have kt : 1000≤t ∧ 8*k≤9*t ∧ 10*t≤9*k := by unfold t; omega
    have top := Nat.mul_le_mul kt.2.1 kt.2.1
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 9] at top
    have a := Nat.mul_le_mul_right (q+1) (show 64≤4*(k-c)-(4*t+1) by omega)
    exact ⟨t,by omega,by omega,by omega,by omega⟩
  · let t := k-c-2
    rw [Nat.pow_two] at high
    have a := Nat.mul_le_mul_right (q+1) (show 7≤4*(k-c)-(4*t+1) by unfold t; omega)
    refine ⟨t,high,?_,?_,?_⟩ <;> unfold t at * <;> omega

theorem close_sum (p : Plane q I) (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k) (hq : k≤q) (high : q≤(k-c-2)^2)
    (small : 4*F≤k^2) (u : (k^2)*(k-c) ≤ S Y (wt I X) + F) :
    10000*q≤k+10000*k := by
  apply Nat.le_of_not_gt
  intro far
  obtain ⟨t,ht,tp,h⟩ := window hc hk hq high (Nat.le_of_lt far)
  obtain ⟨C,nC,sz,all⟩ := pb
  have up := mix p nx ny sx sy nC (fun y => (all y).mpr trivial) sz ht tp
  have e : 4*((k^2)*(k-c)) ≤ 4*S Y (wt I X)+k^2 := by omega
  have v := Nat.mul_le_mul_left (q+1) e
  have kk := Nat.mul_le_mul_right (c*c) hc
  have cd := Nat.mul_le_mul_right c hc
  have kp : 0<k^2 := Nat.pow_pos (by omega)
  rw [← Nat.pow_two k] at h
  have w := Nat.mul_lt_mul_of_pos_right h kp
  rw [Nat.add_mul,Nat.mul_assoc 4 (k^2), Nat.add_mul (4*t) 1, Nat.one_mul,
    Nat.add_mul (4*t*(q+1)), Nat.mul_assoc 4 t, Nat.mul_assoc 4 (t*(q+1)),
    Nat.mul_assoc 4 (k-c),Nat.mul_assoc 4 ((k-c)*(q+1))] at w
  rw [Nat.mul_add,Nat.mul_left_comm (q+1) 4,Nat.mul_left_comm (q+1) 4] at v
  rw [show (q+1)*(k^2*(k-c))= (k-c)*(q+1)*k^2 by ac_rfl] at v

  omega

theorem close_orders (p : Plane q I) (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k) (hq : k≤q) (high : q≤(k-c-2)^2)
    (small : 4*F≤k^2) (u : deviation (k-c) (rev I) Y X ≤ F) :
    10000*q≤k+10000*k := by
  have lo : S Y (fun _ => k-c) ≤ S Y (fun y => wt I X y +
      ((wt I X y-(k-c)) + (k-c-wt I X y))) := S_le fun _ _ => by omega
  rw [S_const,sy,S_add] at lo
  change S Y (fun y => wt I X y - (k-c) + (k-c - wt I X y)) ≤ F at u
  exact close_sum p pb nx ny sx sy hc hk hq high small (by omega)

end Square.Geom
