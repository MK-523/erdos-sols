import DesignRamsey
import GapConsequence

namespace E552.Design
open E552.Reg E552.Strong

/-- In every fixed residue class, arbitrarily late positive examples
can coexist with prime-power-free windows. The degree loss is fixed
after the window, residue and precision have been chosen. -/
theorem positive_blocks (L W J Q M z a : Nat) (hz : z<M)
    (ha : J+W+2*M+2 ≤ 2*a) :
    let c := loss a Q
    ∃ k, L ≤ k ∧ c+1 ≤ k ∧ k%M=z ∧
      (∀ x : Nat, k-W ≤ x → x ≤ k+J+W → ¬ Gap.IsPrimePower x) ∧
      ∀ i, i≤J → Host (k+i) c (Q+1) (2*a+1) := by
  intro c
  let b := 2*a+1
  let bound := L+c+2*(b+1)+strong_threshold (3*b+10)+Block.limit (Q+1) c+1
  obtain ⟨v,hv,_,gap,_,good⟩ := Gap.exact_interval bound (W+J+W+2*M)
  obtain ⟨k,kl,kh,rem⟩ := residue_in_range hz (v-(J+W+2*M))
  have size : bound ≤ k := by omega
  refine ⟨k,by unfold bound at size; omega,by unfold bound at size; omega,rem,?_,?_⟩
  · intro x low high
    exact gap x (by omega) (by omega)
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
    (show v-K+2 < b by unfold b K; omega) (by omega) (by omega)
    (odd_loss_parity K a) sub
  have gain : Block.start b (Q+1) ≤ c := by unfold c loss half b; omega
  exact Design.improve (k:=K) (c:=c) gain (by omega) (odd_loss_parity K (half a Q)) reg

#print axioms positive_blocks
end E552.Design
