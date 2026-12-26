import BlockFactor
import PosFlatCut

namespace E552.Strong
open E552.Defect E552.PosSpec E552.Unrestricted E552.Reg

/-- The coefficient B is independent of the final loss c and precision m. -/
def Host (k c m B : Nat) : Prop :=
  ∃ H : Rows, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
    (∀ x, x<k^2 → (H x).length=k-c) ∧ 2 ≤ k-c ∧
    Thin.MaxConnected (k^2) (k-c) H ∧ Super.SuperConnected (k^2) (k-c) H ∧
    Flat (k^2) (B*k) H ∧ Block.CommonBound k c m H

theorem forget {k c m B : Nat} (h : Host k c m B) : RegularHost (k^2) (k-c) := by
  obtain ⟨H,s,u,reg,_⟩ := h
  exact ⟨H,s,u,reg⟩

theorem improve {k c m a : Nat} (ac : Block.start a m ≤ c)
    (large : Block.limit m c ≤ k) (par : k^2*(k-c)%2=0)
    (h : RegularHost (k^2) (k-a)) : Host k c m (4*a+7) := by
  obtain ⟨G,s,u,deg⟩ := h
  obtain ⟨H,t,v,_,reg,mx,sup,flat,many⟩ := Block.factor s u deg ac large par
  have ck : 2 ≤ k-c := by unfold Block.limit Super.threshold at large; omega
  exact ⟨H,t,v,reg,ck,mx,sup,flat,many⟩

/-- A uniform criterion, with B and L fixed before the precision
parameter, the degree loss and the root are chosen. -/
theorem bounded_iff_uniform :
    ¬ UnboundedSaving ↔ ∃ b L : Nat, ∀ m c k : Nat, Block.start b m ≤ c →
      L ≤ k → Block.limit m c ≤ k → k^2*(k-c)%2=0 → Host k c m (4*b+7) := by
  constructor
  · intro h
    obtain ⟨a,all⟩ := all_admissible.mp h
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    refine ⟨2*a+1,L,?_⟩
    intro m c k hc hk big par
    exact improve hc big par (R k hk (odd_loss_parity k a))
  · rintro ⟨b,L,all⟩
    apply all_admissible.mpr
    refine ⟨Block.start b 1, fun c hc => ⟨L+Block.limit 1 c,?_⟩⟩
    intro k hk par
    exact forget (all 1 c k (by omega) (by omega) (by omega) par)

def coeff (a : Nat) := 4*(2*a+1)+7
def half (a Q : Nat) := Block.start (2*a+1) (Q+1) + Q*coeff a
def loss (a Q : Nat) := 2*half a Q+1

/-- At this loss, even Q times the quadratic-form coefficient is at most
the defect degree. -/
theorem ratio {k a Q : Nat} (hk : loss a Q + 1 ≤ k) :
    let d := k-loss a Q
    Q*(coeff a*k)+d*d+1 ≤ k^2+d := by
  let c := loss a Q
  let d := k-c
  have dk : d+c=k := by unfold d c; omega
  have e : Q*coeff a ≤ c := by unfold c loss half; omega
  have bound := Nat.mul_le_mul_right k e
  have square := Nat.mul_le_mul_left d (show d ≤ k by unfold d; omega)
  have sq : d*k+c*k=k*k := by rw [← Nat.add_mul,dk]
  change Q*(coeff a*k)+d*d+1 ≤ k^2+d
  rw [Nat.pow_two, ← Nat.mul_assoc Q]
  unfold d c at *
  omega

/-- Unrestricted Erdős 552(ii) expressed using only the stronger class. -/
theorem iff_blocks (Q W J : Nat → Nat) :
    UnboundedSaving ↔ ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ loss a (Q a)+1 ≤ k ∧
      k % stride (2*W a+J a+2) = W a+2 ∧
      (∀ x : Nat, k-W a ≤ x → x ≤ k+J a+W a → ¬ Gap.IsPrimePower x) ∧
      ∀ j : Nat, j ≤ J a → ¬ Host (k+j) (loss a (Q a)) (Q a+1) (coeff a) := by
  constructor
  · intro h a L
    obtain ⟨k,hk,_,rem,bad⟩ := prescribed_block h (half a (Q a)) (J a)
      (L+W a+3+loss a (Q a)) _ _ (stride_size (W a) (J a))
    exact ⟨k,by omega,by omega,rem,factorial_window rem (by omega),
      fun j hj H => bad j hj (forget H)⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨a,all⟩ := all_admissible.mp no
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    let c := loss a (Q a)
    obtain ⟨k,hk,_,_,_,bad⟩ := h a (L+Block.limit (Q a+1) c)
    have ac : Block.start (2*a+1) (Q a+1) ≤ c := by unfold c loss half; omega
    exact bad 0 (Nat.zero_le _) (improve (c:=c) ac (by omega)
      (odd_loss_parity k (half a (Q a))) (R k (by omega) (odd_loss_parity k a)))

#print axioms bounded_iff_uniform
#print axioms iff_blocks
end E552.Strong
