import Geom11Far
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}


theorem scale11 (hc : 2048≤c) (hk : 512*(2*c+1)^6 ≤ k) :
    10000*(c*(c*c))≤k ∧ (2*c+1)^2*(k+c+1) ≤ 4*k^2 := by
  have cs := Nat.mul_le_mul_right c hc
  have cb := Nat.mul_le_mul_right (c*c) hc
  have e : 1≤c^3 := Nat.pow_pos (by omega)
  have f := Nat.mul_le_mul_left (c^3) e
  rw [Nat.mul_one,← Nat.pow_add] at f
  change c^3 ≤ c^6 at f
  have g := Nat.pow_le_pow_left (show 2*c≤2*c+1 by omega) 6
  rw [Nat.mul_pow] at g
  change 64*c^6 ≤ _ at g
  have cc : c^3=c*(c*c) := by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm]
  have kk : 10000*(c*(c*c))≤k := by omega
  have bd := Nat.pow_le_pow_left (show 2*c+1≤3*c by omega) 2
  rw [Nat.mul_pow,Nat.pow_two c] at bd
  have h := Nat.mul_le_mul (show (2*c+1)^2≤2*k by omega) (show k+c+1≤2*k by omega)
  rw [Nat.mul_mul_mul_comm,← Nat.pow_two k] at h
  exact ⟨kk,h⟩

theorem all_orders (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 512*(2*c+1)^6 ≤ k) (kl : c≤k) (high : q≤(k-c-2)^2)
    (u : deviation (k-c) I X Y ≤ F) (v : deviation (k-c) (rev I) Y X ≤ F) :
    (2*c+1)^2*(k+c+1) ≤ 16*F := by
  obtain ⟨big,bd⟩ := scale11 hc hk
  by_cases small : 4*F≤k^2
  · have hq : k≤q := by
      obtain ⟨A,_,la,mem⟩ := pa
      have sub := nx.length_le_of_subset (show X⊆A from fun {_} _ => (mem _).mpr trivial)
      rw [sx,la,Nat.pow_two] at sub
      apply Nat.le_of_not_gt
      intro lo
      have a := Nat.mul_le_mul (show q+1≤k by omega) (show q+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at a
      cases q with
      | zero => have := Nat.mul_le_mul kl kl; have := Nat.mul_le_mul hc hc; omega
      | succ q => omega
    have close := close_orders p pb nx ny sx sy hc big hq high small v
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hq
    let b := (2*z+1)*k+z*z+z+1
    have total : b+k^2 = (k+z)*(k+z)+(k+z)+1 := by
      unfold b
      rw [Nat.pow_two,Nat.add_mul (2*z),Nat.one_mul,Nat.mul_assoc 2 z k,
        Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k z]
      omega
    obtain ⟨B,s⟩ := partition_of (b:=b) pa nx (by rw [sx,total])
    obtain ⟨D,r⟩ := partition_of (b:=b) pb ny (by rw [sy,total])
    have line := balance (h:=z+c+1) p s r (by omega) u
    rw [sx] at line
    have hit := offset hc big (s:=z) (by omega) rfl (inside p s r (by omega)) line small
    subst z
    exact square_bound p pa pb nx ny sx sy hc kl (by omega) u v
  · omega

end Square.Geom
#print axioms Square.Geom.all_orders
