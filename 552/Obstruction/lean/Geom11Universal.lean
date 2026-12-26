import Geom11Full
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

open E552

/-- Total ordered mismatch lower bound for every projective plane up
    to the square of the target degree minus two. The two labelings are
    completely independent. Arbitrary simple regular graphs qualify. -/
theorem universal {G : Rows} (p : Plane q I)
    (pa : Size (fun _ : α => True) (q*q+q+1))
    (pb : Size (fun _ : β => True) (q*q+q+1))
    (P : Nat → α) (Q : Nat → β)
    (ip : ∀ x, x<k^2 → ∀ y, y<k^2 → P x = P y → x = y)
    (iq : ∀ x, x<k^2 → ∀ y, y<k^2 → Q x = Q y → x = y)
    (s : Simple (k^2) G) (deg : ∀ x, x<k^2 → (G x).length=k-c)
    (small : 2048≤c) (kl : c≤k) (large : 512*(2*c+1)^6 ≤ k)
    (high : q≤(k-c-2)^2) :
    (2*c+1)^2*(k+c+1) ≤ 16*distance (List.range (k^2)) (List.range (k^2))
      (fun x y => I (P x) (Q y)) (fun x y => y ∈ G x) := by
  let J := fun x y => I (P x) (Q y)
  let R := fun x y => y ∈ G x
  let Z := List.range (k^2)
  have a := dev_le J R Z Z (regular_dist s deg R (fun _ _ _ _ => Iff.rfl))
  have b := dev_le (rev J) (rev R) Z Z (regular_dist s deg (rev R)
    (fun x xb y yb => ⟨s.symm y yb x,s.symm x xb y⟩))
  rw [distance_dual] at b
  apply all_orders p pa pb (map_no ip) (map_no iq) (by simp) (by simp) small large kl high
  · rw [mapped]; exact a
  · rw [mapped]; exact b

end Square.Geom
#print axioms Square.Geom.universal
