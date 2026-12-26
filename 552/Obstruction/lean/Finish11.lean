import Pins
import Cover11

namespace E552.Counting
open E552.Defect E552.Reg

theorem modest {k c z : Nat} (order : Reg.strong_threshold (c+z)<k)
    (size : (32*c*c)^2 ≤ k) : 32*c*c*z ≤ k := by
  by_cases h : z≤32*c*c
  · rw [Nat.pow_two] at size
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) size
  unfold Reg.strong_threshold at order
  have hi := (Nat.max_lt.mp order).2
  exact Nat.le_trans
    (Nat.mul_le_mul (by omega : 32*c*c≤8*(c+z)+1) (by omega : z≤10*(c+z)+1))
    (Nat.le_of_lt hi)

theorem finish {k c z g d : Nat} {G R K : Rows}
    (hc : 1≤c) (hd : k=d+c) (ng : g≤k)
    (u : UniqueCommon (k^2) G) (deg : ∀ x, x<k^2 → (G x).length=g)
    (r : Reg.Sub (k^2) G R (d+1)) (pins : Reg.Sub (k^2) R K 0)
    (budget : ∀ x, x<k^2 → (K x).length ≤ z)
    (order : Reg.strong_threshold (c+z)<k) (par : k^2*d%2=0) :
    ∃ H, Cover.Valid (k^2) d H ∧ Cover.Sub (k^2) H R ∧ Cover.Sub (k^2) K H := by
  let n := k^2
  have ur : UniqueCommon n R := by
    intro x hx y hy ne a ax ay b bx by'
    exact u x hx y hy ne a (r.2.1 x hx ax) (r.2.1 y hy ay)
      b (r.2.1 x hx bx) (r.2.1 y hy by')
  let E : Rows := fun _ => []
  have se : Simple n E := by constructor <;> simp [E]
  have pn : Pres.Pins n R K E :=
    ⟨pins.1,se,pins.2.1,fun _ _ => List.nil_subset _,fun _ _ _ hy => False.elim (List.not_mem_nil hy)⟩
  have room : 101*(c+z)<k := by
    unfold Reg.strong_threshold at order
    exact (Nat.max_lt.mp order).1
  have le (x) (hx : x<n) : (K x).length ≤ d := by
    have := budget x hx
    omega
  have mn (x) (hx : x<n) : k+(K x).length ≤ d+(c+z) := by
    have := budget x hx
    omega
  have lo (x) (hx : x<n) : d+1+(E x).length ≤ (R x).length := by
    exact r.2.2 x hx
  have hi (x) (hx : x<n) : (R x).length ≤ d+(c+z)+(E x).length := by
    have l := (r.1.nodup x hx).length_le_of_subset (r.2.1 x hx)
    rw [deg x hx] at l
    omega
  have even : S (V (k^2)) (fun _ => d)%2=0 := by
    rw [S_const,List.length_range]
    exact par
  have pos : 0<c+z := by omega
  obtain ⟨H,sh,sub,reg,kh,_⟩ := Pres.extend (f:=fun _ => d) (C:=c+z) (k:=k)
    r.1 ur pn le mn lo hi even pos order
  have uh : UniqueCommon n H := by
    intro x hx y hy ne a ax ay b bx by'
    exact ur x hx y hy ne a (sub x hx ax) (sub y hy ay)
      b (sub x hx bx) (sub y hy by')
  exact ⟨H,⟨sh,uh,reg⟩,sub,kh⟩

#print axioms modest
#print axioms finish
end E552.Counting
