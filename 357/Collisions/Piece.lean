import APCubic
import APStretch

/-! One stretch of w+2 successive terms in arithmetic progression.
Discard its first term to ensure the quotient of the starting value by d is positive. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2500000
variable {S : ℕ → ℕ} {m n w c d : ℕ}

theorem piece_cubic (g : Increasing S m n) (wm : w+2 ≤ m)
    (dp : 0 < d) (prog : ∀ i ≤ w+1, S (i+1)-S i = c+d*i) :
    ∃ a, d*(a+w) ≤ n ∧
      w^3 ≤ (2*a+w)*1*max (2240*d*w) (3200*d^2*(collisions S m).card) := by
  let a := (c+d*1)/d-1
  let r := (c+d*1)%d
  have rp : r < d := Nat.mod_lt _ dp
  have clean : defects S m d r a w = 0 :=
    affine_stretch (c:=c) (l:=1) g dp (by omega) (by simp)
      (fun i _ hi => prog i (by omega))
  have hi := g.cap (w+1) (by omega)
  have eq := prog (w+1) le_rfl
  have ac : d*a ≤ c+d*1 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have bound : d*(a+w) ≤ n := by
    rw [Nat.mul_add]
    rw [Nat.mul_succ] at eq
    rw [Nat.mul_one] at ac
    omega
  have strong := ap_cubic g rp a w
  rw [clean] at strong
  exact ⟨a,bound,strong⟩

#print axioms piece_cubic
end Credit357
