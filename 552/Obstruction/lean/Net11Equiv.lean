import Net11Frame
import GapConsequence

namespace E552.Frame
open E552.Reg E552.Unrestricted

/-- In the bounded case a single constant B suffices. The deficit graph
admits 2(c-B) parallel classes for every admissible large loss c. -/
theorem bounded_iff_uniform :
    ¬ UnboundedSaving ↔ ∃ B L : Nat, ∀ c k : Nat, B<c → L≤k →
      418*c^2 ≤ k → k^2*(k-c)%2=0 → Host k c (2*(c-B)) := by
  constructor
  · intro h
    obtain ⟨a,all⟩ := all_admissible.mp h
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    refine ⟨2*a+4,L,?_⟩
    intro c k bc lk big par
    exact project (b:=2*a+1) (by omega) (by omega) big par
      (R _ (by omega) (odd_loss_parity _ a))
  · rintro ⟨B,L,all⟩
    apply all_admissible.mpr
    refine ⟨B,fun c bc => ⟨L+418*c^2,?_⟩⟩
    intro k hk par
    exact forget (all c k bc (by omega) (by omega) par)

def shift (q : Nat) := 2*q+1
def loss (a q : Nat) := 2*(a+q+2)+1

/-- The unrestricted conjecture through partial parallel classes in a
regular defect graph on a prime-power-free window of prescribed length. -/
theorem iff_blocks (Q W J : Nat → Nat) :
    UnboundedSaving ↔ ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ loss a (Q a)+1 ≤ k ∧
      k % stride (2*W a+J a+2) = W a+2 ∧
      (∀ x : Nat, k-W a ≤ x → x ≤ k+J a+W a → ¬ Gap.IsPrimePower x) ∧
      ∀ i : Nat, i ≤ J a → ¬ Host (k+i) (loss a (Q a)) (2*shift (Q a)) := by
  constructor
  · intro h a L
    obtain ⟨k,hk,_,rem,bad⟩ := prescribed_block h (a+Q a+2) (J a)
      (L+W a+3+loss a (Q a)) _ _ (stride_size (W a) (J a))
    exact ⟨k,by omega,by omega,rem,factorial_window rem (by omega),
      fun i hi H => bad i hi (forget H)⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨a,all⟩ := all_admissible.mp no
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    let c := loss a (Q a)
    obtain ⟨k,hk,_,_,_,bad⟩ := h a (L+418*c^2)
    exact bad 0 (Nat.zero_le _) (project (b:=2*a+1) (by unfold shift; omega)
      (by unfold shift loss; omega) (by show 418*c^2≤k+0; omega)
      (odd_loss_parity _ (a+Q a+2)) (R _ (by omega) (odd_loss_parity _ a)))

/-- In every fixed residue class, arbitrarily late positive examples
can coexist with prime-power-free windows. The degree loss is fixed
after the window, residue and precision have been chosen. -/
theorem positive_blocks (L W J Q M z a : Nat) (hz : z<M)
    (ha : J+W+2*M+2 ≤ 2*a) :
    let c := loss a Q
    ∃ k, L ≤ k ∧ c+1 ≤ k ∧ k%M=z ∧
      (∀ x : Nat, k-W ≤ x → x ≤ k+J+W → ¬ Gap.IsPrimePower x) ∧
      ∀ i, i≤J → Host (k+i) c (2*shift Q) := by
  intro c
  let b := 2*a+1
  let bound := L+c+2*(b+1)+strong_threshold (3*b+10)+418*c^2+1
  obtain ⟨v,hv,_,gap,_,good⟩ := Gap.exact_interval bound (W+J+W+2*M+shift Q)
  obtain ⟨k,kl,kh,rem⟩ := residue_in_range hz (v-(J+W+2*M+shift Q))
  have size : bound ≤ k := by omega
  refine ⟨k,by unfold bound at size; omega,by unfold bound at size; omega,rem,?_,?_⟩
  · intro x low high
    exact gap x (by omega) (by omega)
  intro i hi
  let K := k+i+shift Q
  obtain ⟨pos,avoid⟩ := good K (by unfold K; omega) (by unfold K; omega)
  let d := K-(v-K)
  rw [show K^2+K-(v-K)=K^2+d by unfold d; omega] at avoid
  have host : Unrestricted.Host (K^2+d) d := (Unrestricted.host_iff _ _).mpr avoid
  have sub := Unrestricted.shrink (m:=d) host (by unfold d; omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel,show d-2=K-(v-K+2) by unfold d; omega] at sub
  have le : bound ≤ K := by unfold K; omega
  unfold bound at le
  have reg := host_to_loss strong_threshold (@regularize) (b:=b)
    (show v-K+2 < b by unfold b K; omega) (by omega) (by omega)
    (odd_loss_parity K a) sub
  exact project (b:=b) (by unfold shift; omega) (by unfold c loss shift b; omega)
    (by omega) (odd_loss_parity _ (a+Q+2)) reg

#print axioms bounded_iff_uniform
#print axioms iff_blocks
#print axioms positive_blocks
end E552.Frame
