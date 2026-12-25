import SimpleResultMin
import SimpleMany
import SimpleSpare

/-! # Simultaneous height and multiplicity for two groups
The same irreducible families realize the finite minimum upper bound
and the exponential multiplicity lower bound.
-/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 2) P Unit} {u k : ℕ} {c : Params P} {E : Finset ℕ}

theorem result (h : Huge u) (big : ∀ p ∈ E, 1000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^5) (card : E.card ≤ 43)
    (rows : d.SimpleRows u)
    (apart : ∀ n ∈ SimpleBase.ns E (u^46), ∀ j, n.Coprime (d.width j))
    (bd : d.Bounds c) (hk : u^180 ≤ k)
    (size : Digits.count (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) +
      d.count = k) :
    leastModulus k ≤ u^200 ∧ 2^k ≤ (familyAt k (u^200)).card ^ 130 := by
  have base := SimpleBase.foundation h.big card big
  have dense (z : ℕ) (le : z ≤ u^46) :
      z ≤ 2 * (Digits.available (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) z).card :=
    SimpleBase.half card big le
  have mat := rows.material base (SimpleBase.length_le _ _) apart (stock h small) dense
  have endpt := synthesis base bd mat size le_rfl
  obtain ⟨T,sub,large,many,info⟩ := d.simpleMany rows.large rows.cop
  have density := heavy h rows.num rows.gate rows.Hhi rows.phi rows.med rows.r2
    rows.thi (SimpleBase.count_le h.big E) hk size many
  refine ⟨endpt.minimum,?_⟩
  have count := endpt.count.trans (card_le_card
    (show qualifying k (u^200) _ ⊆ familyAt k (u^200) from filter_subset _ _))
  refine le_trans ?_ (Nat.pow_le_pow_left count 130)
  apply mat.rows_ok.exponential T sub large density
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    rw [e]
    exact (rows.abundant dense p q ne).1
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    rw [e]
    exact (rows.abundant dense p q ne).2

#print axioms result
end E1189.Simple
