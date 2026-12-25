import SimpleCompactCapacity

/-! # Simultaneous height, reciprocal sum and multiplicity -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {P : Type} [Fintype P] [LinearOrder P]
    {d : Data (Fin 2) P Unit} {u k x : ℕ} {c : Params P} {E : Finset ℕ} {y : ℚ}

theorem compact_feed (h : Huge u) (big : ∀ p ∈ E, 1000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^5) (card : E.card ≤ 43)
    (b : d.SimpleRows u)
    (apart : ∀ n ∈ SimpleBase.ns E (u^46), ∀ j, n.Coprime (d.width j))
    (hx : 21*u^200 ≤ 80*x) :
    d.Feed (SimpleBase.ns E (u^46)) (SimpleBase.expo (u^46)) x (d.H 0) (fun _ => 0) := by
  have old := b.feed (SimpleBase.foundation h.big card big) (SimpleBase.length_le _ _) apart
    (stock h small) (fun _ le => SimpleBase.half card big le)
  refine ⟨old.large, old.cop, old.apart, old.present, ?_, old.slots, ?_⟩
  · intro n hn
    have pos : 0 < d.H 0 := (Nat.pow_pos h.pos).trans_le (b.Hlo 0)
    apply (Nat.le_div_iff_mul_le pos).mpr
    have upper := (compact_base h big card hx).bound n hn
    exact (Nat.mul_le_mul (upper.trans ((b.twice 46).trans (b.power (by decide : 46+1 ≤ 92))))
      ((b.Hhi 0).trans (b.power (by decide : 86 ≤ 87)))).trans (compact_small h hx)
  · intro r hr
    have pos : 0 < r := by
      obtain ⟨l,_,rfl⟩ := mem_image.mp hr
      exact Nat.zero_lt_of_lt (outer_large d.width d.supp l (d.support_used l) b.large)
    obtain ⟨a,_,rfl⟩ := (d.row_iff b.large b.cop r).mp hr
    rw [d.fiber_count b.large b.cop]
    rcases b.small_or_cross a with ⟨ht,hs⟩ | ⟨w,rfl⟩
    · exact (hs.trans (stock h small)).trans
        (SimpleRows.stock_le pos ((Nat.mul_le_mul_left _ ht).trans (compact_small h hx)))
    · rw [SimpleRows.cross_product]
      exact (Nat.le_add_right _ _).trans (compact_cross b big card hx w.val.1 w.val.2)

structure Compressed (k x : ℕ) (y : ℚ) : Prop where
  witness : ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id ≤ x ∧ y ≤ reciprocal S
  minimum : leastModulus k ≤ x
  reciprocalMaximum : y ≤ maxReciprocal k
  count : 2^k ≤ (qualifying k x y).card ^ 130

theorem compact_result (h : Huge u) (big : ∀ p ∈ E, 1000 ≤ p)
    (small : ∀ p ∈ E, p ≤ u^5) (card : E.card ≤ 43)
    (b : d.SimpleRows u)
    (apart : ∀ n ∈ SimpleBase.ns E (u^46), ∀ j, n.Coprime (d.width j))
    (bd : d.Bounds c) (hk : u^180 ≤ k)
    (sz : Digits.count (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) +
      d.count = k) (hx : 21*u^200 ≤ 80*x)
    (mass : y ≤ Digits.baseline (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46))) :
    Compressed k x y := by
  have base := compact_base h big card hx
  have feed := compact_feed h big small card b apart hx
  have lower : y ≤ Digits.baseline (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46)) +
      Digits.massEstimate (SimpleBase.expo (u^46)) (SimpleBase.ns E (u^46))
        d.outsideProduct (fun _ => 0) := by
    simpa [Digits.massEstimate, Digits.transfer] using mass
  have endpt := feed.synthesis base bd sz lower
  obtain ⟨T,sub,large,many,info⟩ := d.simpleMany b.large b.cop
  have density := heavy h b.num b.gate b.Hhi b.phi b.med b.r2
    b.thi (SimpleBase.count_le h.big E) hk sz many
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
end E1189.Simple

