import Gap25
namespace E1189.TwentyFive
open Finset Zones
set_option maxRecDepth 100000
set_option maxHeartbeats 350000000



/-- r=0..11 specifies a fibre where all three rows can be used.
r=12..14 specifies the shared residue modulo 3 in the other case. -/
def zone25 (e u v w t r bonus : ℕ) : Finset ℕ :=
  (range 24).filter fun x =>
    let z := score e u v w x + (if e ≠ 60 ∧ x%12 = t then 1 else 0) + bonus
    x%12 = r ∨ 5 ≤ z ∨
      (e ≠ 45 ∧ (if r < 12 then x%6 = r%6 else x%3 = r%3) ∧ 4 ≤ z)

def strong : Finset ℕ := insert 45 (insert 60 F)

def singleParity (s : Finset ℕ) := ∃ b ∈ range 2, ∀ x ∈ s, x%2 ≠ b

instance (s : Finset ℕ) : Decidable (singleParity s) := by
  unfold singleParity
  infer_instance

def passes25 (u v w t r : ℕ) : Prop :=
  let X := zone25 0 u v w t r 0
  let Y := zone25 0 u v w t r 1
  6 ≤ X.card → X.card ≤ 7 ∧
    (singleParity Y ∨ (X.card = 6 ∧ pairBoth X)) ∧
    (7 ≤ X.card → r < 12 ∧ ∀ e ∈ strong, (zone25 e u v w t r 0).card ≤ 6)

instance (u v w t r : ℕ) : Decidable (passes25 u v w t r) := by
  unfold passes25
  dsimp only
  infer_instance


end E1189.TwentyFive
