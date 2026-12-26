import Geom11Sums
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


/-- Total absolute discrepancy in the induced degrees on one side. -/
noncomputable def deviation (d : Nat) (I : α → β → Prop) (X : List α) (Y : List β) :=
  S X (fun x => (wt (rev I) Y x - d) + (d - wt (rev I) Y x))

theorem partition_of (pa : Size (fun _ : α => True) (q*q+q+1))
    (nx : X.Nodup) (total : b+X.length=q*q+q+1) : ∃ B, Partition q b B X := by
  have eq : Size (fun _ : α => True) (X.length+b) := by
    rw [Nat.add_comm,total]
    exact pa
  have sz : Size (fun x => x ∈ X) X.length := ⟨X,nx,rfl,fun _ => Iff.rfl⟩
  obtain ⟨B,nb,lb,mem⟩ := Size.outside eq sz
  refine ⟨B,List.nodup_append.mpr ⟨nb,nx,?_⟩,?_,lb,total⟩
  · exact fun x hx y hy e => (mem x).mp hx (e.symm ▸ hy)
  · intro x
    rw [List.mem_append,mem]
    exact (Classical.em _).symm

theorem budget_of {d : Nat} (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (hd : h+d=q+1) (u : deviation d I X Y ≤ F) :
    Budget h F I B X D := by
  let f := fun x => (wt (rev I) Y x - d) + (d - wt (rev I) Y x)
  refine ⟨fun x => if x ∈ X then f x else 0,fun x hx =>
      if_neg (fun he => s.missing he hx),?_,?_⟩
  · rw [← restrict s.kept s.nd (List.subset_append_right _ _) f]
    exact u
  · intro x hx
    simp only [if_pos hx]
    have e : wt (rev I) D x + wt (rev I) Y x = q+1 := by
      rw [← wt_add]
      exact wt_all p.dual r.nd r.cover x
    unfold f
    omega

/-- Thresholds and the removed-label arithmetic for a square block. -/
theorem critical_parameters (small : 2048≤c) (_kl : c≤k)
    (large : 512*(2*c+1)^6 ≤ k+c)
    (few : F ≤ ((2*c+1)*(2*c+1))*((k+c)+1)) :
    ∃ b t L, b+k^2=(k+c)*(k+c)+(k+c)+1 ∧ Scale (k+c) (2*c+1) b t F L := by
  let h := 2*c+1
  let L := 8*h*(h*h)
  let b := 2*c*k+c*c+k+c+1
  let t := c*c+2*c
  have eq : b+k^2=(k+c)*(k+c)+(k+c)+1 := by
    unfold b
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k c,Nat.mul_assoc 2]
    omega
  have window : 8*(L*L)=512*h^6 := by
    unfold L
    rw [show 512=8*8*8 from rfl]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  refine ⟨b,t,L,eq,⟨by omega,?_,?_,?_,rfl,Nat.le_trans (Nat.le_of_eq window) large,few⟩⟩
  · unfold t
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_mul_mul_comm 2 c 2 c]
    omega
  · unfold t
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_mul_mul_comm 2 c 2 c]
    omega
  · unfold t b
    rw [Nat.add_mul (2*c),Nat.one_mul,Nat.mul_add (2*c),Nat.mul_add (2*c),
      Nat.mul_one,Nat.mul_assoc 2 c c]
    omega

/-- At order q=k+c, induced degree errors in any k² by k² submatrix
    must have total on at least one side of order c² q. -/
theorem square_bound (p : Plane (k+c) I)
    (pa : Size (fun _ : α => True) ((k+c)*(k+c)+(k+c)+1))
    (pb : Size (fun _ : β => True) ((k+c)*(k+c)+(k+c)+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (small : 2048≤c) (kl : c≤k) (large : 512*(2*c+1)^6 ≤ k+c)
    (u : deviation (k-c) I X Y ≤ F) (v : deviation (k-c) (rev I) Y X ≤ F) :
    (2*c+1)^2*(k+c+1) ≤ 16*F := by
  rw [Nat.pow_two]
  by_cases few : F ≤ (2*c+1)*(2*c+1)*(k+c+1)
  · obtain ⟨b,t,L,eq,a⟩ := critical_parameters small kl large few
    obtain ⟨B,s⟩ := partition_of (b:=b) pa nx (by rw [sx,eq])
    obtain ⟨D,r⟩ := partition_of (b:=b) pb ny (by rw [sy,eq])
    exact obstruction p s r (budget_of p s r (by omega) u) (budget_of p.dual r s (by omega) v) a
  · omega

end Square.Geom
#print axioms Square.Geom.square_bound

