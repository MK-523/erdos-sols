import Pins

namespace E552.Balanced
open E552.Defect E552.Reg
variable {k a b t r : Nat} {G F : Rows}

/-- A directed prescription of t forbidden edges per vertex, with at most
    r incoming prescriptions, can be realized as a spanning regular subgraph. -/
theorem pin_group
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (ab : a+t+r+1≤b)
    (par : k^2*(k-b)%2=0) (large : strong_threshold (b+1000)<k)
    (len : ∀ x, x<k^2 → (F x).length=t)
    (cap : ∀ v, v<k^2 → ((List.range (k^2)).filter (fun x => decide (v ∈ F x))).length ≤ r) :
    ∃ R, Simple (k^2) R ∧ (∀ x, x<k^2 → R x ⊆ G x) ∧
      (∀ x, x<k^2 → (R x).length=k-b) ∧
      ∀ x, x<k^2 → ∀ y ∈ F x, y ∉ R x := by
  let J := fun x => (G x).filter fun y => decide (y ∈ F x ∨ x ∈ F y)
  let K : Rows := fun _ => []
  have mem (x y) : y ∈ J x ↔ y ∈ G x ∧ (y ∈ F x ∨ x ∈ F y) := by simp [J]
  have sj : Simple (k^2) J := {
    nodup := fun x hx => List.filter_sublist.nodup (s.nodup x hx)
    bound := fun x hx y hy => s.bound _ hx _ ((mem x y).mp hy).1
    loopless := fun x hx hy => s.loopless x hx ((mem x x).mp hy).1
    symm := fun x hx y hy => (mem y x).mpr
      ⟨s.symm x hx y ((mem x y).mp hy).1,((mem x y).mp hy).2.symm⟩
  }
  have sk : Simple (k^2) K := by constructor <;> simp [K]
  have pins : Pres.Pins (k^2) G K J := by
    refine ⟨sk,sj,fun _ _ => List.nil_subset _,fun x _ y h => ((mem x y).mp h).1,?_⟩
    simp [K]
  have bound (x) (hx : x<k^2) : (J x).length ≤ t+r := by
    let T := (List.range (k^2)).filter fun y => decide (x ∈ F y)
    have sub : J x ⊆ F x ++ T := by
      intro y hy
      apply List.mem_append.mpr
      exact Or.imp_right (fun e => List.mem_filter.mpr
        ⟨List.mem_range.mpr (sj.bound x hx y hy),decide_eq_true e⟩) ((mem x y).mp hy).2
    have e := (sj.nodup x hx).length_le_of_subset sub
    rw [List.length_append,len x hx] at e
    have h : T.length ≤ r := cap x hx
    omega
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
  refine ⟨R,sr,sub,reg,?_⟩
  intro x hx y hy e
  exact out x hx y ((mem x y).mpr ⟨sub x hx e,.inl hy⟩) e

#print axioms pin_group
end E552.Balanced
