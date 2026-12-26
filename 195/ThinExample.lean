import ThinCount
namespace Erdos195.Thin
set_option maxHeartbeats 3000000

theorem idDiv : Divergence (fun n => n) := by
  intro k q A hq
  have ge : ∀ j : Nat, j ≤ 3^j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have : 0 < (3:Nat)^j := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have gain : ∀ j, q ≤ j → 3^j ≤
      (budget (fun n => n) k q (j+1) - budget (fun n => n) k q j) * q := by
    intro j le
    unfold budget
    simp only [← Nat.add_assoc,Nat.pow_succ]
    have l := power (i:=j) (j:=k+j) (by omega)
    have p := ge j
    have u := Nat.div_mul_le_self (3^(k+j)) q
    have v := Nat.div_add_mod (3^(k+j)*3) q
    have r := Nat.mod_lt (3^(k+j)*3) hq
    rw [Nat.mul_comm q] at v
    rw [Nat.sub_mul]
    omega
  have h : ∀ m : Nat, m * 3^(q+m) ≤ spent (fun n => n) k q (q+m) * q * 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have p := gain (q+m) (by omega)
      rw [← Nat.add_assoc,spent,Nat.pow_succ,Nat.succ_mul,
        Nat.add_mul (3*spent _ _ _ _) _, Nat.mul_assoc 3,
        ← Nat.mul_assoc m]
      omega
  let m := A*q*3+1
  refine ⟨q+m,?_⟩
  have p := h m
  have c : A*3^(q+m)*q*3 < m * 3^(q+m) := by
    unfold m
    rw [Nat.add_mul (A*q*3) 1,Nat.one_mul]
    have e : ∀ z : Nat, A*z*q*3 = A*q*3*z := by intro z; ac_rfl
    rw [e]
    have : 0 < (3:Nat)^(q+(A*q*3+1)) := Nat.pow_pos (by decide)
    omega
  exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_le
    (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right q bad)) (Nat.lt_of_lt_of_le c p)

theorem few (H : Nat → Nat) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i=x) ∧
      Shell.FiveFree f ∧ Counts f (fun N => N) ∧
      ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
        H (f i).natAbs + 2*(f i).natAbs < (f j-f i).natAbs :=
  sublinear (fun _ _ h => h) idDiv (fun B => ⟨B,Nat.le_refl _⟩) H

#print axioms few
end Erdos195.Thin
