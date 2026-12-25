import SimpleRows
import SimpleHeavy

/-! # The finite minimum bound for the two-group construction -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 2) P Unit} {u k : ℕ} {c : Params P} {E : Finset ℕ}

theorem result_min (h : Huge u) (big : ∀ p ∈ E, 1000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^5) (card : E.card ≤ 43)
    (rows : d.SimpleRows u)
    (apart : ∀ n ∈ SimpleBase.ns E (u^46), ∀ j, n.Coprime (d.width j))
    (bd : d.Bounds c)
    (size : Digits.count (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) +
      d.count = k) : leastModulus k ≤ u^200 := by
  have base := SimpleBase.foundation h.big card big
  have dense (z : ℕ) (le : z ≤ u^46) :
      z ≤ 2 * (Digits.available (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) z).card :=
    SimpleBase.half card big le
  have mat := rows.material base (SimpleBase.length_le _ _) apart (stock h small) dense
  have endpt := synthesis base bd mat size le_rfl
  exact endpt.minimum

#print axioms result_min
end E1189.Simple
