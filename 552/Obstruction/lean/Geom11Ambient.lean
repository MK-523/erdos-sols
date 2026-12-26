import Geom11Universal
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


theorem induced_count (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y) :
    S Y (wt I X) + b*(q+1)=X.length*(q+1) + S D (wt I B) := by
  have a : S D (wt I (B++X)) = b*(q+1) := by
    refine (S_eq (g:=fun _ => q+1) (fun y _ => wt_all p s.nd s.cover y)).trans ?_
    rw [S_const,r.lb]
  have z : S (D++Y) (wt I X)=X.length*(q+1) := by
    rw [swapWeight]
    exact (S_eq (g:=fun _ => q+1) (fun x _ => wt_all p.dual r.nd r.cover x)).trans
      (S_const X _)
  rw [sAppend] at z
  rw [swapWeight,sAppend,← swapWeight I B D,← swapWeight I X D] at a
  omega

/-- Above the critical order k+c the whole induced incidence relation
    already has too few flags, so discarding more can never suffice. -/
theorem too_few (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 512*(2*c+1)^6 ≤ k) (kl : c≤k)
    (lo : k+c<q) (high : q≤(k-c-2)^2) :
    4*S Y (wt I X)+k^2 < 4*(k^2*(k-c)) := by
  obtain ⟨big,_⟩ := scale11 hc hk
  apply Nat.lt_of_not_ge
  intro no
  let F := k^2*(k-c) - S Y (wt I X)
  have fe : 4*F≤k^2 := by unfold F; omega
  have gain : k^2*(k-c) ≤ S Y (wt I X)+F := by unfold F; omega
  have hq : k≤q := by omega
  have close := close_sum p pb nx ny sx sy hc big hq high fe gain
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq
  let b := (2*z+1)*k+z*z+z+1
  have total : b+k^2 = (k+z)*(k+z)+(k+z)+1 := by
    unfold b
    rw [Nat.pow_two,Nat.add_mul (2*z),Nat.one_mul,Nat.mul_assoc 2 z k,
      Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k z]
    omega
  obtain ⟨B,s⟩ := partition_of (b:=b) pa nx (by rw [sx,total])
  obtain ⟨D,r⟩ := partition_of (b:=b) pb ny (by rw [sy,total])
  have e := induced_count p s r
  rw [sx,show k+z+1=(k-c)+(z+c+1) by omega,Nat.mul_add (k^2),
    Nat.mul_comm (k^2) (z+c+1),← show k+z+1=(k-c)+(z+c+1) by omega] at e
  exact high_offset hc big (s:=z) (b:=b) (by omega) (by omega) rfl
    (inside p s r (by omega)) (by omega) fe

/-- Below k+c, the surplus is at least a quarter of a flag per row. -/
theorem too_many (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 512*(2*c+1)^6 ≤ k) (kl : c≤k)
    (lo : k≤q) (high : q<k+c) :
    4*(k^2*(k-c))+k^2 < 4*S Y (wt I X) := by
  obtain ⟨big,_⟩ := scale11 hc hk
  apply Nat.lt_of_not_ge
  intro no
  let F := S Y (wt I X)-k^2*(k-c)
  have fe : 4*F≤k^2 := by unfold F; omega
  have gain : S Y (wt I X) ≤ k^2*(k-c)+F := by unfold F; omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lo
  let b := (2*z+1)*k+z*z+z+1
  have total : b+k^2 = (k+z)*(k+z)+(k+z)+1 := by
    unfold b
    rw [Nat.pow_two,Nat.add_mul (2*z),Nat.one_mul,Nat.mul_assoc 2 z k,
      Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k z]
    omega
  obtain ⟨B,s⟩ := partition_of (b:=b) pa nx (by rw [sx,total])
  obtain ⟨D,r⟩ := partition_of (b:=b) pb ny (by rw [sy,total])
  have e := induced_count p s r
  rw [sx,show k+z+1=(k-c)+(z+c+1) by omega,Nat.mul_add (k^2),
    Nat.mul_comm (k^2) (z+c+1),← show k+z+1=(k-c)+(z+c+1) by omega] at e
  exact low_offset hc big (s:=z) (by omega) (b:=b) rfl (by omega) fe

end Square.Geom
#print axioms Square.Geom.too_few
#print axioms Square.Geom.too_many
