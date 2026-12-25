import TenAdjust
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {a : Choice u} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}

theorem vanishes (atp : allowed p₀ t) {p : Big u} (small : p.val ≤ u^1002) (b : Q u) : t p b = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (atp.2 p b).trans
  have g : p ∉ active u := fun hp => small.not_gt (mem_filter.mp hp).2
  cases b <;> simp [bump,fill,topT,g,small.not_gt]

theorem specials (h : Huge u) (atp : allowed p₀ t) (p : Big u) : t p none ≤ u^791 := by
  have h1 := atp.2 p none
  have m := Bigger h (show 790 < 791 by decide)
  have g : 1 ≤ u^790 := Nat.pow_pos h.pos
  simp only [bump,fill,topT,zero_add] at h1
  split_ifs at h1 <;> omega

theorem regulars (atp : allowed p₀ t) (p : Big u) (q : Mid u) : t p (some q) ≤ topT p (some q) := by
  simpa [bump,fill] using atp.2 p (some q)

theorem regLimit (atp : allowed p₀ t) (p : Big u) (q : Mid u) : t p (some q) ≤ u^198 := by
  apply (regulars atp p q).trans
  simp only [topT]
  split
  · next lo =>
    have := sc_pow lo 1100 (j:=198) rfl
    omega
  · exact Nat.zero_le _

theorem midSize : Fintype.card (Mid u) ≤ u^800 := by
  rw [Fintype.card_coe]
  have ss : medium u ⊆ Icc 1 (u^800) := by
    intro q hq
    have e := q_range (u:=u) ⟨q,hq⟩
    exact mem_Icc.mpr ⟨e.1.pos,e.2.2⟩
  simpa using card_le_card ss

theorem aLimit (h : Huge u) (atp : allowed p₀ t) (p : Big u) : (form a R t).A p ≤ u^999 := by
  change (∑ q : Option (Mid u), t p q) ≤ _
  rw [Fintype.sum_option]
  have z := sum_le_card_nsmul univ (fun q => t p (some q)) (u^198) (fun q _ => regLimit atp p q)
  rw [card_univ,smul_eq_mul] at z
  have l := z.trans (Nat.mul_le_mul_right _ midSize)
  rw [← pow_add,show 800+198=998 by decide] at l
  have f := specials h atp p
  have g := Nat.pow_le_pow_right h.pos (by decide : 791 ≤ 998)
  have m := Bigger h (show 998 < 999 by decide)
  omega

theorem heightLo (h : Huge u) (p : Big u) : u^801 ≤ height p :=
  by unfold height;split;exact Nat.pow_le_pow_right h.pos (by decide);exact le_rfl

theorem heightHi (h : Huge u) (p : Big u) : height p ≤ u^1001 :=
  by unfold height;split;exact le_rfl;exact Nat.pow_le_pow_right h.pos (by decide)

theorem aGap (h : Huge u) (atp : allowed p₀ t) (p : Big u) :
    400*(form a R t).A p ≤ height p := by
  unfold height
  split
  · have := aLimit (a:=a) (R:=R) h atp p
    have b := Bigger h (show 999 < 1001 by decide)
    omega
  · next hp =>
    change 400*(∑ q, t p q) ≤ _
    simp [vanishes atp (le_of_not_gt hp)]

theorem peak (h : Huge u) (atp : allowed p₀ t) (a : Choice u) (p : Big u) (b : Q u) :
    depthQ b * t p b ≤ u^798 := by
  cases b with
  | none =>
    have := specials h atp p
    have e := Bigger h (show 791 < 798 by decide)
    rw [depthQ];omega
  | some q =>
    exact (Nat.mul_le_mul (depth_bounds h a (some q)).2.1 (regLimit atp p q)).trans
      (by rw [← pow_add])

theorem degree (h : Huge u) (atp : allowed p₀ t) :
    Fintype.card (Big u) * (1 + ∑ p,(form a R t).A p) * u^800 < 2^(u^2) := by
  have total : (∑ p,(form a R t).A p) ≤ u^2192 := by
    have le := sum_le_card_nsmul univ _ _ (fun p _ => aLimit (a:=a) (R:=R) h atp p)
    rw [card_univ,smul_eq_mul] at le
    exact le.trans ((Nat.mul_le_mul_right _ (size h)).trans (by rw [← pow_add]))
  have le : 1 + ∑ p,(form a R t).A p ≤ u^2193 := by
    have := Bigger h (show 2192 < 2193 by decide)
    have pos : 0 < u^2192 := Nat.pow_pos h.pos
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (size h) le)) ?_
  rw [← pow_add,← pow_add]
  change u^4186 < _
  calc
    _ ≤ (2^u)^4186 := Nat.pow_le_pow_left (Nat.lt_two_pow_self : u < 2^u).le _
    _ = 2^(u*4186) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide) h.big) h.pos)

#print axioms aGap
end E1189.Ten
