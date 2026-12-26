import RegBase

/-!
Reduction to regular square hosts. The regularization lemma is an explicit
argument so the numerical reduction can be checked independently of its proof.
-/

namespace E552.Reg
open E552.Unrestricted

/-- Uniform regularization at bounded distance from the square root. -/
def Regularize (threshold : Nat → Nat) : Prop :=
  ∀ {k d C : Nat} {G : Rows}, Simple (k^2) G → UniqueCommon (k^2) G →
    (∀ x, x < k^2 → d+1 ≤ (G x).length) →
    (∀ x, x < k^2 → (G x).length ≤ d+C) →
    k^2*d%2 = 0 → 0 < C → k ≤ d+C → threshold C < k →
    ∃ R, Sub (k^2) G R d ∧ ∀ x, x < k^2 → (R x).length = d

def RegularHost (N d : Nat) : Prop :=
  ∃ G : Rows, Simple N G ∧ UniqueCommon N G ∧ ∀ x, x < N → (G x).length = d

/-- An even target, equal to k−a or k−a−1 whenever a ≤ k. -/
def EvenDefect : Prop :=
  ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ a ≤ k ∧ ¬ RegularHost (k^2) (2*((k-a)/2))

/-- A two-step count bounds every degree, including when the host
has only a minimum-degree hypothesis. -/
theorem square_upper {k a : Nat} {G : Rows} (hk : 2*(a+1) ≤ k)
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (lo : ∀ x, x < k^2 → k-a ≤ (G x).length) :
    ∀ x, x < k^2 → (G x).length < k+2*(a+1) := by
  let d := k-a
  have sq : k ≤ k^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  have nd : k^2 = k^2-d+d := by unfold d; omega
  have av : Avoid (k^2) (k^2-d) G := ⟨s,u,fun x hx => by
    have h : d ≤ (G x).length := lo x hx
    omega⟩
  have scale : k^2 ≤ (k+2*(a+1))*(d-1) := by
    have e : k*(a+1) ≤ 2*(a+1)*(d-1) := by
      calc
        _ ≤ (2*(d-1))*(a+1) :=
          Nat.mul_le_mul_right _ (show k ≤ 2*(d-1) by unfold d; omega)
        _ = _ := by ac_rfl
    calc
      _ = k*((d-1)+(a+1)) := by
        rw [show d-1+(a+1) = k by unfold d; omega,Nat.pow_two]
      _ ≤ _ := by rw [Nat.mul_add,Nat.add_mul]; exact Nat.add_le_add_left e _
  intro x hx
  have bound := twoStep av nd x hx
  exact Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge
    (Nat.le_trans scale (Nat.mul_le_mul_right _ h)) bound

/-- The subgraph retains the common-neighbor condition. -/
theorem regular_sub {N d : Nat} {G R : Rows} (u : UniqueCommon N G)
    (r : Sub N G R d) (eq : ∀ x, x < N → (R x).length = d) :
    RegularHost N d := by
  refine ⟨R,r.1,?_,eq⟩
  intro x hx y hy ne a ax ay b bx by'
  exact u x hx y hy ne a (r.2.1 x hx ax) (r.2.1 y hy ay)
    b (r.2.1 x hx bx) (r.2.1 y hy by')

/-- The largest even degree strictly below k−a loses at most two units. -/
theorem host_to_even (threshold : Nat → Nat) (reg : Regularize threshold)
    {k a : Nat} (hk : 2*(a+1) ≤ k) (large : threshold (3*a+10) < k)
    (h : Host (k^2) (k-a)) : RegularHost (k^2) (2*((k-(a+1))/2)) := by
  obtain ⟨G,s,u,lo⟩ := h
  let d := 2*((k-(a+1))/2)
  have high := square_upper hk s u lo
  have deg : ∀ x, x < k^2 → d+1 ≤ (G x).length := by
    intro x hx
    have := lo x hx
    unfold d
    omega
  have bound : ∀ x, x < k^2 → (G x).length ≤ d+(3*a+10) := by
    intro x hx
    have := high x hx
    unfold d
    omega
  have par : k^2*d%2 = 0 := by
    have e : k^2*d = 2*(k^2*((k-(a+1))/2)) := by unfold d; ac_rfl
    rw [e]
    omega
  obtain ⟨R,r,eq⟩ := reg s u deg bound par (by omega) (by unfold d; omega) large
  exact regular_sub u r eq

theorem unrestricted_iff_even (threshold : Nat → Nat) (reg : Regularize threshold) :
    UnboundedSaving ↔ EvenDefect := by
  rw [unrestricted_iff_defect]
  constructor
  · intro bad a L
    obtain ⟨k,kl,ka,none⟩ := bad (a+1) L
    refine ⟨k,kl,by omega,?_⟩
    rintro ⟨G,s,u,d⟩
    exact none ⟨G,s,u,fun x hx => by rw [d x hx]; omega⟩
  · intro bad a L
    obtain ⟨k,kl,_,none⟩ := bad (a+1) (L+2*(a+1)+threshold (3*a+10)+1)
    exact ⟨k,by omega,by omega,fun h => none
      (host_to_even threshold reg (by omega) (by omega) h)⟩


/-- Any larger fixed degree loss is permitted, provided the degree sum is even. -/
theorem host_to_loss (threshold : Nat → Nat) (reg : Regularize threshold)
    {k a b : Nat} (ab : a < b) (hk : 2*(b+1) ≤ k)
    (large : threshold (3*b+10) < k) (par : k^2*(k-b)%2 = 0)
    (h : Host (k^2) (k-a)) : RegularHost (k^2) (k-b) := by
  obtain ⟨G,s,u,lo⟩ := h
  have high := square_upper (a:=a) (by omega) s u lo
  have deg : ∀ x, x < k^2 → k-b+1 ≤ (G x).length := by
    intro x hx
    have := lo x hx
    omega
  have bound : ∀ x, x < k^2 → (G x).length ≤ k-b+(3*b+10) := by
    intro x hx
    have := high x hx
    omega
  obtain ⟨R,r,eq⟩ := reg s u deg bound par (by omega) (by omega) large
  exact regular_sub u r eq

/-- Choosing an odd loss makes the degree sum even at every square order. -/
theorem odd_loss_parity (k a : Nat) : k^2*(k-(2*a+1))%2 = 0 := by
  rw [Nat.pow_two,Nat.mul_mod,Nat.mul_mod k k]
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [show (k-(2*a+1))%2 = 0 by omega]

def OddLoss : Prop :=
  ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ 2*a+1 ≤ k ∧ ¬ RegularHost (k^2) (k-(2*a+1))

/-- One exact degree per order, with no rounding or parity condition. -/
theorem unrestricted_iff_odd (threshold : Nat → Nat) (reg : Regularize threshold) :
    UnboundedSaving ↔ OddLoss := by
  rw [unrestricted_iff_defect]
  constructor
  · intro bad a L
    obtain ⟨k,kl,ka,none⟩ := bad (2*a+1) L
    refine ⟨k,kl,ka,?_⟩
    rintro ⟨G,s,u,d⟩
    exact none ⟨G,s,u,fun x hx => Nat.le_of_eq (d x hx).symm⟩
  · intro bad a L
    obtain ⟨k,kl,_,none⟩ := bad a (L+2*(2*a+2)+threshold (3*(2*a+1)+10)+1)
    exact ⟨k,by omega,by omega,fun h => none
      (host_to_loss threshold reg (by omega) (by omega) (by omega) (odd_loss_parity k a) h)⟩

/-- Bounded savings would force regular hosts at all sufficiently large
orders for every larger fixed loss with even degree sum. -/
theorem bounded_iff_regular (threshold : Nat → Nat) (reg : Regularize threshold) :
    ¬ UnboundedSaving ↔ ∃ a : Nat, ∀ b : Nat, a < b →
      ∃ L : Nat, ∀ k : Nat, L ≤ k → k^2*(k-b)%2 = 0 → RegularHost (k^2) (k-b) := by
  constructor
  · intro h
    obtain ⟨a,L,hosts⟩ := bounded_iff_uniform.mp h
    refine ⟨a,fun b ab => ⟨L+2*(b+1)+threshold (3*b+10)+1,?_⟩⟩
    intro k hk par
    exact host_to_loss threshold reg ab (by omega) (by omega) par (hosts k (by omega))
  · rintro ⟨a,all⟩ unbd
    obtain ⟨L,regul⟩ := all (2*a+1) (by omega)
    obtain ⟨k,hk,_,bad⟩ := (unrestricted_iff_odd threshold reg).mp unbd a L
    exact bad (regul k hk (odd_loss_parity k a))

#print axioms E552.Reg.square_upper
#print axioms E552.Reg.host_to_even
#print axioms E552.Reg.unrestricted_iff_even
#print axioms E552.Reg.host_to_loss
#print axioms E552.Reg.unrestricted_iff_odd
#print axioms E552.Reg.bounded_iff_regular

end E552.Reg
