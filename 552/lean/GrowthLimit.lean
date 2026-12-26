import BlockFactor

namespace E552.Block
open E552.Reg

private theorem regular_cost {c b : Nat} (bc : b ≤ c+1000) :
    strong_threshold b ≤ 80*(c*c)+160018*c+80018001 := by
  have up := Nat.mul_le_mul (show 8*b+1 ≤ 8*c+8001 by omega)
    (show 10*b+1 ≤ 10*c+10001 by omega)
  rw [Nat.add_mul (8*c),Nat.mul_add (8*c),Nat.mul_add 8001,
    show 8*c*(10*c)=80*(c*c) by rw [Nat.mul_mul_mul_comm],
    show 8*c*10001 = 80008*c by rw [Nat.mul_right_comm],
    ← Nat.mul_assoc 8001 10] at up
  unfold strong_threshold
  omega

private theorem scale {a m c : Nat} (ac : start a m ≤ c) :
    10000000*((rate m)^2) ≤ c := by
  let r := rate m
  have rp : 1 ≤ r := by unfold r rate; omega
  have h : 1000 ≤ 1000*r := by omega
  have l := Nat.mul_le_mul (Nat.mul_le_mul_left 65536 h) h
  have t := Nat.mul_le_mul_left (65536*(1000*r)*(1000*r))
    (show 1 ≤ (a+1)^2 from Nat.pow_pos (by omega))
  rw [Nat.mul_one] at t
  have b : 10000000 ≤ 2*budget a r := by
    unfold budget
    omega
  unfold start at ac
  dsimp only at ac
  rw [Nat.pow_two,Nat.mul_comm 10000000]
  exact Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_trans (Nat.le_add_left _ _) ac)

/-- A uniform quadratic estimate, with the common leading contribution
417 from the two regularization costs and the separator threshold. -/
theorem limit_tight {a m c : Nat} (ac : start a m ≤ c) :
    limit m c ≤ 418*c^2 := by
  let r := rate m
  have rs : 10000000*(r^2) ≤ c := scale ac
  have rp : 1 ≤ r := by unfold r rate; omega
  have r2 : r ≤ r^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_right r rp
  have cs : 10000000*c ≤ c*c := Nat.mul_le_mul_right c (by omega)
  have sc : 10000000*(c*r^2) ≤ c*c := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ rs
  have u : 1000000*(c+r+1)*r^2 ≤ 3000000*(c*r^2) := by
    rw [← Nat.mul_assoc 3000000]
    exact Nat.mul_le_mul_right _ (by omega)
  have v : 100*(1000*r)*c ≤ 100000*(c*r^2) := by
    rw [← Nat.mul_assoc 100 1000, Nat.mul_assoc (100*1000),Nat.mul_comm r c]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r2)
  have w : 64*(2*c+601)*(2*c+601) ≤ 256*(c*c)+153856*c+23116864 := by
    rw [Nat.mul_add 64,Nat.add_mul,Nat.mul_add,Nat.mul_add,
      show 64*(2*c)*(2*c)=256*(c*c) by rw [← Nat.mul_assoc 64 2, Nat.mul_mul_mul_comm],
      show 64*(2*c)*601=76928*c by rw [← Nat.mul_assoc 64 2, Nat.mul_right_comm],
      Nat.mul_assoc (64*601) 2]
    omega
  have h := regular_cost (c:=c) (b:=c+1000) (Nat.le_refl _)
  have j := regular_cost (c:=c) (b:=c-200+1000) (Nat.add_le_add_right (Nat.sub_le c 200) _)
  unfold limit Super.threshold
  rw [← show r = rate m from rfl,Nat.pow_two c]
  omega

theorem limit_bound {a m c : Nat} (ac : start a m ≤ c) :
    limit m c ≤ 4000000*c^2 :=
  Nat.le_trans (limit_tight ac) (Nat.mul_le_mul_right _ (by decide))

end E552.Block
