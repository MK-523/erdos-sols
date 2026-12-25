import TenLoad
import TenDisjoint
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {a : Choice u} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}

theorem medOk (h : Huge u) (atp : allowed p₀ t) :
    (form a R t).MediumBounds (fun _ => u^798) (u^2) (u^800) where
  rpos b := lt_of_lt_of_le (by decide) (depth_bounds h a b).1
  hi b := (depth_bounds h a b).2.2.2
  width p b := peak h atp a p b
  mp := Nat.pow_pos h.pos
  dp := Nat.pow_pos h.pos
  bp _ := Nat.pow_pos h.pos
  scale p := by
    have l := aGap (a:=a) (R:=R) h atp p
    have s := heightLo h p
    have e := Bigger h (show 800 < 801 by decide)
    change 200*((form a R t).A p + u^2*u^798) ≤ height p
    rw [← pow_add,show 2+798=800 by decide]
    omega
  degree := degree h atp

theorem spare (h : Huge u) (atp : allowed p₀ t) (ru : ∀ p, R p ≤ topR p)
    (a : Choice u) (p : Big u) :
    (form a R t).h p + (form a R t).A p + (form a R t).R p + u^800 ≤ p.val := by
  have l := aGap (a:=a) (R:=R) h atp p
  have r := (ru p).trans (topR_bounds h p).2.1
  have s := heightLo h p
  have e := Nat.pow_le_pow_right h.pos (show 398 ≤ 800 by decide)
  have f := Nat.pow_le_pow_right h.pos (show 800 ≤ 801 by decide)
  have g : 10^12*height p ≤ p.val := by
    unfold height
    split
    · next gt => exact (Bigger h (show 1001 < 1002 by decide)).trans gt.le
    · exact (Bigger h (show 801 < 802 by decide)).trans (prime_range h p).2.1.le
  change height p + (form a R t).A p + R p + u^800 ≤ p.val
  omega

theorem testers (h : Huge u) (atp : allowed p₀ t) (p : Big u) :
    ∃ q : Big u, side p ≠ side q ∧ ∀ b, t q b = 0 := by
  let j : Fin 17 := if side p = 0 then 1 else 0
  have jn : side p ≠ j := by unfold j;split <;> simp_all
  let r := 802 + 23*j.val
  have lim : r ≤ 825 := by unfold r j;split <;> decide
  have hr : r ∈ indices := mem_Ico.mpr (by unfold r;omega)
  have hm := band_card h (r:=r) (by unfold r;omega) (by omega)
  have pp : 0 < u^r := Nat.pow_pos h.pos
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (band u r).card by omega)
  refine ⟨⟨q,contains h hr hq⟩,?_,vanishes atp ((mem_band.mp hq).2.2.trans
    (Nat.pow_le_pow_right h.pos (by omega)))⟩
  change side p ≠ groupIx (Nat.log u (q-1))
  have g : groupIx r = j := by apply Fin.ext;rw [group_index hr];unfold r;omega
  rw [level hq,g]
  exact jn

theorem forceTen (h : Huge u) (atp : allowed p₀ t) (rl : ∀ p, 1 ≤ R p)
    (ru : ∀ p, R p ≤ topR p) (a : Choice u) : ∃ c, (form a R t).Bounds c := by
  have fit : (form a R t).Fits := by
    constructor
    · intro i
      have j : (form a R t).J i ≤ Fintype.card (Big u) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact j.trans ((size h).trans ((Nat.pow_le_pow_right h.pos (show 1193 ≤ 1194 by decide)).trans
        (a.prod i).1))
    · exact fun q => (depth_bounds h a q).2.2.1
    · exact fun p => (Nat.le_add_right _ _).trans (spare h atp ru a p)
  refine ⟨_,fromScale (d:=form a R t) (separated h) ?_ ?_ ?_ ?_ rfl fit
    (fun i => (a.prime (.inl i)).one_lt) (onto h) (medOk h atp) ?_ rl (testers h atp)⟩
  · exact fun p q ne => (Nat.coprime_primes (prime_range h p).1 (prime_range h q).1).mpr
      (fun eq => ne (Subtype.ext eq))
  · exact fun p => (Nat.pow_le_pow_right h.pos (by decide : 801 ≤ 802)).trans (prime_range h p).2.1.le
  · exact fun p => (Nat.mul_le_mul_left p.val (ru p)).trans (topR_bounds h p).2.2
  · intro p
    exact (heightLo h p).trans (Nat.le_mul_of_pos_left _ (by decide))
  · intro b
    refine ⟨p₀,lt_of_lt_of_le ?_ (atp.1 p₀ b)⟩
    simp [seed]

#print axioms forceTen
end E1189.Ten
