import Tune11
import Multiplicity11

namespace E552.Reserve
open E552.Defect E552.Network E552.Reg E552.Unrestricted

theorem profile_uniform :
    ¬UnboundedSaving ↔ ∃ B L : Nat, ∀ k c t b : Nat, L ≤ k → limit c t ≤ k →
      B<b → b<c → k^2*(k-b)%2=0 → k^2*(k-c)%2=0 → Tuned k c B b t := by
  constructor
  · intro no
    obtain ⟨B,L,all⟩ := Frame.bounded_iff_uniform.mp no
    refine ⟨B,L,?_⟩
    intro k c t b lk big Bb bc pb pc
    obtain ⟨_,pre,aa,ac,at'⟩ := scale (Nat.le_of_lt bc) big
    exact tune (all b k Bb lk pre pb) Bb bc pre pc aa ac at'
  · rintro ⟨B,L,all⟩
    apply all_admissible.mpr
    refine ⟨2*B+1,fun c bc => ⟨L+limit c 0,?_⟩⟩
    intro k big pc
    obtain ⟨H,s,u,reg,_⟩ := all k c 0 (2*B+1) (by omega) (by omega)
      (by omega) bc (odd_loss_parity k B) pc
    exact ⟨H,s,u,reg⟩

theorem family_uniform :
    ¬UnboundedSaving ↔ ∃ B L : Nat, ∀ k c t m : Nat, L ≤ k → limit c t ≤ k →
      2*(B+1)*m ≤ c → k^2*(k-c)%2=0 → Catalogue k c B t m := by
  constructor
  · intro no
    obtain ⟨B,L,all⟩ := profile_uniform.mp no
    refine ⟨B,L,?_⟩
    intro k c t m lk big room pc
    refine catalogue (by unfold limit at big; omega) room ?_
    intro i hi
    obtain ⟨lo,up⟩ := inRange hi room
    exact all k c t (stepLoss B i) lk big lo up (odd_loss_parity _ _) pc
  · rintro ⟨B,L,all⟩
    apply all_admissible.mpr
    refine ⟨2*B+1,fun c bc => ⟨L+limit c 0,?_⟩⟩
    intro k big pc
    obtain ⟨H,good,_⟩ := all k c 0 1 (by omega) (by omega) (by omega) pc
    obtain ⟨s,u,reg,_⟩ := good 0 (by decide)
    exact ⟨H 0,s,u,reg⟩

/-- Multiplicity alone, forgetting all special structure. -/
def Rich (k c m : Nat) : Prop :=
  ∃ H : Nat → Rows, (∀ i, i<m → Simple (k^2) (H i) ∧ UniqueCommon (k^2) (H i) ∧
    ∀ x, x<k^2 → (H i x).length=k-c) ∧
    ∀ i j, i<j → j<m → ∀ f : Nat → Nat, ¬ Iso (k^2) (H i) (H j) f

theorem rich {k c B t m : Nat} (h : Catalogue k c B t m) : Rich k c m := by
  obtain ⟨H,good,apart⟩ := h
  refine ⟨H,?_,apart⟩
  intro i hi
  obtain ⟨s,u,reg,_⟩ := good i hi
  exact ⟨s,u,reg⟩

/-- For arbitrary prescribed positive catalogue sizes, it suffices to show
there are too few isomorphism types on a single appropriately chosen root
per B and lower bound. The forward direction even allows whole blocks. -/
theorem multiplicity_test (M : Nat → Nat) (pos : ∀ B, 0<M B) :
    UnboundedSaving ↔ ∀ B L : Nat, ∃ k, L ≤ k ∧
      ¬ Rich k (2*((B+1)*M B)+1) (M B) := by
  constructor
  · intro h B L
    obtain ⟨k,lk,_,_,bad⟩ := prescribed_block h ((B+1)*M B) 0 L 1 0 (by decide)
    refine ⟨k,lk,?_⟩
    rintro ⟨H,good,_⟩
    obtain ⟨s,u,reg⟩ := good 0 (pos B)
    exact bad 0 (by decide) ⟨H 0,s,u,reg⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨B,L,all⟩ := family_uniform.mp no
    let c := 2*((B+1)*M B)+1
    obtain ⟨k,big,bad⟩ := h B (L+limit c 0)
    exact bad (rich (all k c 0 (M B) (by omega) (by omega)
      (by unfold c; rw [Nat.mul_assoc]; omega) (odd_loss_parity _ _)))

#print axioms profile_uniform
#print axioms family_uniform
#print axioms multiplicity_test
end E552.Reserve
