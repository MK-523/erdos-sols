import Construct

/-! # An explicit balanced schedule for the twenty selectors and one gate -/
noncomputable section
namespace E1189.Construct
open Finset

def numberAxis : Option (Fin 20) ≃ Fin 21 :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin])

def roundAxis {P : Type} (h : P → ℕ) (p : P) (u : Fin (h p)) : Option (Fin 20) :=
  numberAxis.symm ⟨u.val % 21,Nat.mod_lt _ (by decide)⟩

theorem roundAxis_balanced {P : Type} (h : P → ℕ) (p : P) (j : Option (Fin 20)) :
    h p / 21 ≤ (univ.filter fun u => roundAxis h p u = j).card := by
  let place (k : Fin (h p / 21)) : Fin (h p) :=
    ⟨(numberAxis j).val + k.val * 21,by
      have hz := (numberAxis j).isLt
      omega⟩
  have small : (numberAxis j).val < 21 := (numberAxis j).isLt
  have pin (k : Fin (h p / 21)) : roundAxis h p (place k) = j := by
    apply numberAxis.injective
    rw [roundAxis,Equiv.apply_symm_apply]
    apply Fin.ext
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt small)
  have count := card_le_card_of_injOn (s:=univ)
    (t:=univ.filter fun u => roundAxis h p u = j) place
    (fun k _ => mem_filter.mpr ⟨mem_univ _,pin k⟩) (by
      intro a _ b _ eq
      have hv := congrArg Fin.val eq
      unfold place at hv
      simp only at hv
      apply Fin.ext
      omega)
  simpa using count

#print axioms roundAxis_balanced
end E1189.Construct
end

