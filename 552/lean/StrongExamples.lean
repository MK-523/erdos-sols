import StrongRamsey
import GapConsequence

namespace E552.Strong
open E552.Reg

/-- Absence of prime powers on a fixed neighborhood cannot exclude
these graphs at every fixed loss. The center is not prescribed modulo
the factorial modulus in this statement. -/
theorem examples (L W J Q : Nat) :
    let a := J+W+2
    let c := loss a Q
    ∃ k, L ≤ k ∧ c+1 ≤ k ∧
      (∀ x : Nat, k-W ≤ x → x ≤ k+J+W → ¬ Gap.IsPrimePower x) ∧
      Gap.IsPrimePower (k+J+W+1) ∧
      RamseyEq ((k+J+W)^2) ((k+J+W)^2+(k+J+W)+1) ∧
      ∀ i, i≤J → Host (k+i) c (Q+1) (coeff a) := by
  intro a c
  let b := 2*a+1
  let bound := L+c+2*(b+1)+strong_threshold (3*b+10)+Block.limit (Q+1) c+1
  obtain ⟨v,hv,pp,gap,value,good⟩ := Gap.exact_interval bound (W+J+W)
  let k := v-(J+W)
  have vk : k+J+W=v := by unfold k; omega
  have size : bound ≤ k := by omega
  refine ⟨k,by unfold bound at size; omega,by unfold bound at size; omega,?_,?_,?_,?_⟩
  · intro x low high
    exact gap x (by omega) (by omega)
  · rw [vk]; exact pp
  · rw [vk]; exact value
  intro i hi
  let K := k+i
  obtain ⟨pos,avoid⟩ := good K (by unfold K; omega) (by unfold K; omega)
  let d := K-(v-K)
  rw [show K^2+K-(v-K)=K^2+d by unfold d; omega] at avoid
  have host : Unrestricted.Host (K^2+d) d := (Unrestricted.host_iff _ _).mpr avoid
  have sub := Unrestricted.shrink (m:=d) host (by unfold d; omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel,show d-2=K-(v-K+2) by unfold d; omega] at sub
  have le : bound ≤ K := by unfold K; omega
  unfold bound at le
  have reg := host_to_loss strong_threshold (@regularize) (b:=b)
    (show v-K+2 < b by unfold b a K; omega) (by omega) (by omega)
    (odd_loss_parity K a) sub
  have gain : Block.start b (Q+1) ≤ c := by unfold c loss half b; omega
  exact improve (k:=K) (c:=c) gain (by omega) (odd_loss_parity K (half a Q)) reg

#print axioms examples
end E552.Strong
