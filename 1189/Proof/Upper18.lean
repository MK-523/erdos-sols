import Upper17
import UpperLast

namespace E1189
open Finset Seven
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000

/-- This witness splits the class modulo 24 in the size-17 witness.
The two new classes force the same residue modulo 24 on every missed point. -/
def U18 : Finset ℕ := (V ∪ Z).erase 24 ∪ {16,48}

theorem cover18 : Covers U18 := by
  apply explicit_cover 1680 (by decide) (fun d => match d with
    | 4 => 1
    | 10 => 1
    | 14 => 1
    | 15 => 2
    | 16 => 7
    | 20 => 3
    | 21 => 2
    | 28 => 3
    | 30 => 7
    | 35 => 4
    | 40 => 19
    | 42 => 5
    | 48 => 31
    | 56 => 55
    | _ => 0) (by decide)
  decide +kernel

theorem irred18 : Irred U18 := by
  have he : insert 24 ((V ∪ Z).erase 24) = V ∪ Z := insert_erase (by decide)
  have hp : Irred (insert 24 ((V ∪ Z).erase 24)) := he.symm ▸ irred17
  apply replaceAt24 (by simp [Valid]) (notMem_erase _ _) hp _ cover18
  intro N hsub hc hn
  apply compressAt24 (L:=840) (q:=2) (by decide) (by decide) _ _ hsub hc hn
  · decide +kernel
  · intro x y h
    obtain ⟨i,j,h48⟩ := h 48 (by decide)
    simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h48 ⊢
    omega

theorem witness18 : 56 ∈ Largest 18 := ⟨U18, irred18, by decide, by decide⟩
theorem upper18 : leastModulus 18 ≤ 56 := (exact_minimum 18 (by decide)).2 witness18
#print axioms upper18

end E1189
