import Pins
namespace E552.Block
open E552.Defect E552.Reg

theorem pin {k a b r : Nat} {G J : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (ab : a+r+1≤b)
    (par : k^2*(k-b)%2=0) (large : strong_threshold (b+1000)<k)
    (sj : Simple (k^2) J) (inc : ∀ x, x<k^2 → J x ⊆ G x)
    (bound : ∀ x, x<k^2 → (J x).length ≤ r) :
    ∃ R, Simple (k^2) R ∧ (∀ x, x<k^2 → R x ⊆ G x) ∧
      (∀ x, x<k^2 → (R x).length=k-b) ∧
      ∀ x, x<k^2 → ∀ y ∈ J x, y ∉ R x := by
  let K : Rows := fun _ => []
  have sk : Simple (k^2) K := by constructor <;> simp [K]
  have pins : Pres.Pins (k^2) G K J := by
    refine ⟨sk,sj,fun _ _ => List.nil_subset _,inc,?_⟩
    simp [K]
  have big : 101*(b+1000)<k := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large
  have even : S (E552.Defect.V (k^2)) (fun _ => k-b) % 2 = 0 := by
    rw [S_const,List.length_range]
    exact par
  have result : Pres.Realizes (k^2) G K J (fun _ => k-b) := by
    apply Pres.extend s u pins _ _ _ _ even (by omega) large
    · simp [K]
    · intro x _
      simp only [K,List.length_nil]
      omega
    · intro x hx
      have := bound x hx
      rw [deg x hx]
      omega
    · intro x hx
      rw [deg x hx]
      omega
  obtain ⟨R,sr,sub,reg,_,out⟩ := result
  exact ⟨R,sr,sub,reg,out⟩
end E552.Block
