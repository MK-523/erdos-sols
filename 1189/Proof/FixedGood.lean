import FixedDefs
import PackedShortMeaning
namespace E1189.Packed.Fixed
set_option maxHeartbeats 1800000
variable {B k z D h a x q i w U V : ℕ}

def Success (B k D h : ℕ) :=
  ∃ a < B^k, ∀ x < 2^k, ∃ q < 2^k, ∃ i < k, Matches B D h a x q i

theorem success_iff :
    Success B k D h ↔ Short.Wins B (fun i : Fin k => digit B D i.val) h := by
  simp only [Success,Matches,Short.Wins,Fin.exists_iff, exists_prop]

theorem all_good (hD : D < B^k) :
    (∀ h < k+1, (∀ i < k, Legal B z D h i) ∧ (Success B k D h ↔ h=k)) ↔
      Short.Good B k z D := by
  simp only [success_iff]
  constructor
  · intro H
    refine ⟨fun i => ⟨((H k (by omega)).1 i.val i.isLt).1,
      ((H k (by omega)).1 i.val i.isLt).2.1⟩, ?_,
      (H k (by omega)).2.mpr rfl,fun i w => ?_⟩
    · intro i j e
      exact Fin.ext ((((H j.val (by omega)).1 i.val i.isLt).2.2).resolve_right
        (fun hn => hn e))
    · exact i.isLt.ne ((H i.val (by omega)).2.mp w)
  · rintro ⟨hd,inj,all,del⟩ h hh
    constructor
    · intro i hi
      have e := hd ⟨i,hi⟩
      change 1 < digit B D i ∧ digit B D i + z < B at e
      refine ⟨e.1,e.2,?_⟩
      by_cases l : h < k
      · exact or_iff_not_imp_right.mpr fun ne =>
          congrArg Fin.val (inj (a₁:=⟨i,hi⟩) (a₂:=⟨h,l⟩) (not_not.mp ne))
      · have : h = k := by omega
        subst h
        right
        have eq : digit B D k = 0 := by simp [digit,Nat.div_eq_of_lt hD]
        omega
    · constructor
      · intro w
        by_contra he
        exact del ⟨h,by omega⟩ w
      · rintro rfl
        exact all

#print axioms all_good
end E1189.Packed.Fixed
