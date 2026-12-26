import Linear11

namespace E552.Robust
open E552.Defect E552.Reg E552.Unrestricted

/-- Every graph of the specified lower degree can be converted into
a high minimum degree graph with a small one-sided deletion cost.
There is no constraint here on how many new edges the repair adds. -/
def Repair (k c p : Nat) : Prop :=
  ∀ G : Rows, Simple (k^2) G → UniqueCommon (k^2) G →
    (∀ i, i<k^2 → (G i).length=k-c) →
    ∃ H : Rows, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
      (∀ i, i<k^2 → k-p≤(H i).length) ∧ 7*edits (k^2) G H < c*k^2

/-- The universal obstruction holds at all large admissible scales if the
saving is bounded. The comparison graph may have arbitrary degree sequence. -/
theorem robust_family :
    ¬ UnboundedSaving ↔ ∃ B L : Nat, ∀ k c p : Nat,
      4*B+2*p+3≤c → L≤k → 418*c^2≤k → k^2*(k-c)%2=0 →
      ∃ G : Rows, Simple (k^2) G ∧ UniqueCommon (k^2) G ∧
        (∀ i, i<k^2 → (G i).length=k-c) ∧
        Frame.Classes (k^2) (k-c) (2*(c-B)) G ∧
        ∀ H : Rows, Simple (k^2) H → UniqueCommon (k^2) H →
          (∀ i, i<k^2 → k-p≤(H i).length) → c*k^2 ≤ 7*edits (k^2) G H := by
  constructor
  · intro no
    obtain ⟨B,L,all⟩ := Frame.bounded_iff_uniform.mp no
    refine ⟨B,L,?_⟩
    intro k c p gap lk big par
    obtain ⟨G,s,u,deg,cl⟩ := all c k (by omega) lk big par
    exact ⟨G,s,u,deg,cl,fun _ h uh low => linear s u deg cl big gap h uh low⟩
  · rintro ⟨B,L,all⟩
    apply all_admissible.mpr
    refine ⟨4*B+2,fun c bc => ⟨L+418*c^2,?_⟩⟩
    intro k big par
    obtain ⟨G,s,u,deg,_⟩ := all k c 0 (by omega) (by omega) (by omega) par
    exact ⟨G,s,u,deg⟩

theorem repair_test :
    UnboundedSaving ↔ ∀ p L : Nat, ∃ k : Nat, L≤k ∧ Repair k (6*p+3) p := by
  constructor
  · intro ub p L
    obtain ⟨k,lk,_,_,bad⟩ := prescribed_block ub (3*p+1) 0 L 1 0 (by decide)
    refine ⟨k,lk,?_⟩
    intro G s u deg
    exact False.elim (bad 0 (by decide) ⟨G,s,u,fun x hx => by rw [deg x hx]; omega⟩)
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨B,L,necessary⟩ := robust_family.mp no
    let c := 6*B+3
    obtain ⟨k,big,repair⟩ := all B (L+418*c^2)
    have par : k^2*(k-c)%2=0 := by
      rw [show c=2*(3*B+1)+1 by unfold c; omega]
      exact odd_loss_parity _ _
    obtain ⟨G,s,u,deg,_,apart⟩ := necessary k c B (by unfold c; omega) (by omega) (by omega) par
    obtain ⟨H,h,uh,low,small⟩ := repair G s u deg
    exact Nat.not_le_of_gt small (apart H h uh low)

end E552.Robust
#print axioms E552.Robust.robust_family
#print axioms E552.Robust.repair_test
