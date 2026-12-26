import Sharp11
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c m L : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

theorem sharp_square (p : Plane (k+c) I)
    (pa : Size (fun _ : α => True) ((k+c)*(k+c)+(k+c)+1))
    (pb : Size (fun _ : β => True) ((k+c)*(k+c)+(k+c)+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (small : 2048≤c) (kl : c≤k) (large : 512*(2*c+1)^6 ≤ k+c)
    (mp : 0<m) (prec : (48*m)^2 ≤ 2*c+1)
    (u : deviation (k-c) I X Y ≤ F) (v : deviation (k-c) (rev I) Y X ≤ F) :
    (m-1)*(c^2*(k+c+1)) ≤ m*F := by
  by_cases few : F ≤ (2*c+1)*(2*c+1)*(k+c+1)
  · obtain ⟨b,t,L,eq,a⟩ := critical_parameters small kl large few
    obtain ⟨B,s⟩ := partition_of (b:=b) pa nx (by rw [sx,eq])
    obtain ⟨D,r⟩ := partition_of (b:=b) pb ny (by rw [sy,eq])
    have g := a.gap
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_mul_mul_comm 2 c 2 c] at g
    have bound := sharp_obstruction p s r (budget_of p s r (by omega) u) (budget_of p.dual r s (by omega) v) a mp prec
    exact Nat.le_trans (Nat.mul_le_mul_left (m-1)
      (Nat.mul_le_mul_right (k+c+1) (show c^2 ≤ t by rw [Nat.pow_two]; omega))) bound
  · have le := Nat.mul_le_mul (show c≤2*c+1 by omega) (show c≤2*c+1 by omega)
    have le' := Nat.mul_le_mul_right (k+c+1) le
    exact Nat.mul_le_mul (by omega) (by rw [Nat.pow_two]; omega)


theorem sharp_all (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (nx : X.Nodup) (ny : Y.Nodup) (sx : X.length=k^2) (sy : Y.length=k^2)
    (hc : 2048≤c) (hk : 512*(2*c+1)^6 ≤ k) (kl : c≤k) (high : q≤(k-c-2)^2)
    (mp : 0<m) (prec : (48*m)^2 ≤ 2*c+1)
    (u : deviation (k-c) I X Y ≤ F) (v : deviation (k-c) (rev I) Y X ≤ F) :
    (m-1)*(c^2*(k+c+1)) ≤ m*F := by
  obtain ⟨big,_⟩ := scale11 hc hk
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
    exact sharp_square p pa pb nx ny sx sy hc kl (by omega) mp prec u v
  · have c1 := Nat.mul_le_mul_right c hc
    have c2 := Nat.mul_le_mul_right (c*c) hc
    have le := Nat.mul_le_mul (show 8*(c*c)≤k by omega) (show k+c+1≤2*k by omega)
    rw [Nat.mul_assoc 8,Nat.mul_left_comm k 2] at le
    rw [Nat.pow_two] at small
    exact Nat.mul_le_mul (by omega) (by rw [Nat.pow_two]; omega)


open E552

/-- Total ordered mismatch lower bound for every projective plane up
    to the square of the target degree minus two. The two labelings are
    completely independent. Arbitrary simple regular graphs qualify. -/
theorem asym_lower {G : Rows} (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (P : Nat → α) (Q : Nat → β)
    (ip : ∀ x, x<k^2 → ∀ y, y<k^2 → P x = P y → x = y)
    (iq : ∀ x, x<k^2 → ∀ y, y<k^2 → Q x = Q y → x = y)
    (s : Simple (k^2) G) (deg : ∀ x, x<k^2 → (G x).length=k-c)
    (small : 2048≤c) (kl : c≤k) (large : 512*(2*c+1)^6 ≤ k)
    (high : q≤(k-c-2)^2) (mp : 0<m) (prec : (48*m)^2 ≤ 2*c+1) :
    (m-1)*(c^2*(k+c+1)) ≤ m*distance (List.range (k^2)) (List.range (k^2))
      (fun x y => I (P x) (Q y)) (fun x y => y ∈ G x) := by
  let J := fun x y => I (P x) (Q y)
  let R := fun x y => y ∈ G x
  let Z := List.range (k^2)
  have a := dev_le J R Z Z (regular_dist s deg R (fun _ _ _ _ => Iff.rfl))
  have b := dev_le (rev J) (rev R) Z Z (regular_dist s deg (rev R)
    (fun x xb y yb => ⟨s.symm y yb x,s.symm x xb y⟩))
  rw [distance_dual] at b
  apply sharp_all p pa pb (map_no ip) (map_no iq) (by simp) (by simp) small large kl high mp prec
  · rw [mapped]; exact a
  · rw [mapped]; exact b

end Square.Geom
#print axioms Square.Geom.asym_lower

