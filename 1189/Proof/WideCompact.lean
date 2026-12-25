import WideCompactCapacity
import WideMany

/-! # Simultaneous height, reciprocal sum and multiplicity -/
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 17) P Unit} {u k x : ℕ} {c : Params P} {E : Finset ℕ} {y : ℚ}

theorem compact_feed (h : Huge u) (big : ∀ p ∈ E, 100000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^60) (card : E.card ≤ 358)
    (b : d.WideRows u)
    (apart : ∀ n ∈ WideBase.ns E (u^800), ∀ j, n.Coprime (d.width j))
    (hx : 101*u^2400 ≤ 400*x) :
    d.Feed (WideBase.ns E (u^800)) (WideBase.expo (u^800)) x (d.H 0) (fun _ => 0) := by
  have base := compact_base h big card hx
  refine ⟨b.large, b.cop, apart, b.pin.1, ?_, ?_, ?_⟩
  · intro n hn
    have pos : 0 < d.H 0 := (Nat.pow_pos h.pos).trans_le (b.Hlo 0)
    apply (Nat.le_div_iff_mul_le pos).mpr
    have le1 := (base.bound n hn).trans ((b.twice 800).trans (b.power (show 800+1 ≤ 1202 by decide)))
    have le2 := b.Hhi 0
    exact (Nat.mul_le_mul le1 le2).trans (compact_small h hx)
  · intro r hr
    by_cases he : r = d.H 0
    · subst r
      simpa using ((WideBase.length_le E (u^800)).trans b.pin.2.1)
    · simp [he]
  · intro r hr
    have pos : 0 < r := by
      obtain ⟨l,_,rfl⟩ := mem_image.mp hr
      exact Nat.zero_lt_of_lt (outer_large d.width d.supp l (d.support_used l) b.large)
    obtain ⟨a,_,rfl⟩ := (d.row_iff b.large b.cop r).mp hr
    rw [d.fiber_count b.large b.cop]
    rcases b.small_or_cross a with ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨w,rfl⟩
    · exact (hs.trans (stock h small)).trans
        (WideRows.stock_le pos ((Nat.mul_le_mul_left _ ht).trans (compact_small h hx)))
    · have sm : u^1145 * u^1253 ≤ x := by
        rw [← pow_add]
        have := Bigger h (show 1145+1253 < 2400 by decide)
        omega
      exact (hs.trans (mid_stock h small)).trans
        (WideRows.stock_le pos ((Nat.mul_le_mul_left _ ht).trans sm))
    · rw [WideRows.cross_product]
      exact (Nat.le_add_right _ _).trans (compact_cross b big card hx w.val.1 w.val.2)

structure Compressed (k x : ℕ) (y : ℚ) : Prop where
  witness : ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id ≤ x ∧ y ≤ reciprocal S
  minimum : leastModulus k ≤ x
  reciprocalMaximum : y ≤ maxReciprocal k
  count : 2^k ≤ (qualifying k x y).card ^ 130

theorem compact_result (h : Huge u) (big : ∀ p ∈ E, 100000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^60) (card : E.card ≤ 358)
    (b : d.WideRows u)
    (apart : ∀ n ∈ WideBase.ns E (u^800), ∀ j, n.Coprime (d.width j))
    (bd : d.Bounds c) (hk : u^2390 ≤ k)
    (sz : Digits.count (WideBase.expo (u^800)) (WideBase.ns E (u^800)) +
      d.count = k) (hx : 101*u^2400 ≤ 400*x)
    (mass : y ≤ Digits.baseline (WideBase.expo (u^800)) (WideBase.ns E (u^800))) :
    Compressed k x y := by
  have base := compact_base h big card hx
  have feed := compact_feed h big small card b apart hx
  have lower : y ≤ Digits.baseline (WideBase.expo (u^800)) (WideBase.ns E (u^800)) +
      Digits.massEstimate (WideBase.expo (u^800)) (WideBase.ns E (u^800))
        d.outsideProduct (fun _ => 0) := by
    simpa [Digits.massEstimate, Digits.transfer] using mass
  have endpt := feed.synthesis base bd sz lower
  obtain ⟨T,sub,large,many,info⟩ := d.wideMany b.large b.cop
  have density := heavy h b.num b.gate b.Hhi b.phi b.med b.r2
    b.thi (WideBase.count_le h.big E) hk sz many
  refine ⟨endpt.witness,endpt.minimum,endpt.reciprocalMaximum,
    feed.exponential base bd sz lower sub large density ?_ ?_⟩
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    rw [e]
    exact compact_cross b big card hx p q
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    simp [ne]

#print axioms compact_result
end E1189.Wide
