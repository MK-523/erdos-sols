import Layers11Rows
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

open Square.Critical (Ordered)
variable {d N : Nat}

/-- Divide an increment into complete layers and one possible partial
layer. The upper endpoint uses a full last layer. -/
private theorem splitLayers {u w a : Nat} (up : 0<u) (wp : 0<w)
    (lo : a≤N) (hi : N≤a+w*u) :
    ∃ h m, h+1≤w ∧ m≤u ∧ N=a+h*u+m := by
  by_cases top : N=a+w*u
  · have e : (w-1)*u+u=w*u := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel wp]
    exact ⟨w-1,u,by omega,by omega,by omega⟩
  let t := N-a
  have few : t/u<w := (Nat.div_lt_iff_lt_mul up).mpr (by unfold t; omega)
  have eq := Nat.mod_add_div t u
  rw [Nat.mul_comm u] at eq
  exact ⟨t/u,t%u,few,Nat.le_of_lt (Nat.mod_lt _ up),by unfold t at *; omega⟩

theorem smallInterval (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (small : 2*(q-2*c)≤q) (lo : (q-1)*(q-2*c+1)≤N)
    (hi : N≤2*(q-2*c)*(q-1)) : ∃ D, Ordered q N (q-2*c) D := by
  have endpt : (q-1)*(q-2*c+1)+(q-2*c-1)*(q-1)=2*(q-2*c)*(q-1) := by
    rw [Nat.mul_comm (q-1),←Nat.add_mul,show q-2*c+1+(q-2*c-1)=2*(q-2*c) by omega]
  rw [←endpt] at hi
  obtain ⟨h,m,hb,mb,rfl⟩ := splitLayers (by omega) (by omega) lo hi
  exact lowLayers e cp room (by omega) (by omega) (by omega)

theorem largeInterval (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (large : q<2*(q-2*c)) (lo : (q-1)*(q-2*c+1)≤N)
    (hi : N≤q^2+(q-2*c)-1) : ∃ D, Ordered q N (q-2*c) D := by
  let a := (q-1)*(q-2*c+1)
  let w := (2*c)*(q-1)
  have thick : 2*c+2≤q-2*c := by
    obtain ⟨v,hv⟩ := evenField e
    omega
  have wide : q-2*c≤w := by
    have x := Nat.mul_le_mul_right (q-1) (show 1≤2*c by omega)
    rw [Nat.one_mul] at x
    unfold w; omega
  have endpt : a+w+1=q^2 := by
    unfold a w
    rw [Nat.mul_comm (q-1),←Nat.add_mul,show q-2*c+1+2*c=q+1 by omega,Nat.add_mul,Nat.one_mul,
      Nat.pow_two]
    have z : q*(q-1)+q=q*q := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤q by omega)]
    omega
  by_cases lower : N≤a+w
  · obtain ⟨h,m,hb,mb,rfl⟩ := splitLayers (u:=q-1) (w:=2*c) (by omega) (by omega) lo lower
    exact lowLayers e cp room (by omega) (by omega) (by omega)
  · have bot : a≤N-(q-2*c) := by omega
    have top : N-(q-2*c)≤a+w := by omega
    obtain ⟨h,m,hb,mb,eq⟩ := splitLayers (u:=q-1) (w:=2*c) (by omega) (by omega) bot top
    rw [show N=a+h*(q-1)+m+(q-2*c) by omega]
    exact highLayers e cp room (by omega) (by omega) (by omega)

/-- Complete range of the layered construction. -/
def last (q d : Nat) := if q<2*d then q^2+d-1 else 2*d*(q-1)

theorem interval (e : Elements K q) (even : d%2=0) (minD : 4≤d) (maxD : d+2≤q)
    (lo : (q-1)*(d+1)≤N) (hi : N≤last q d) :
    ∃ D, Ordered q N d D := by
  let c := (q-d)/2
  have eq : d=q-2*c := by
    obtain ⟨v,hv⟩ := evenField e
    unfold c; omega
  have cp : 0<c := by unfold c; omega
  rw [eq] at lo hi ⊢
  unfold last at hi
  split at hi
  · exact largeInterval e cp (by omega) (by omega) lo hi
  · exact smallInterval e cp (by omega) (by omega) lo hi

end Square.Layers
#print axioms Square.Layers.interval
