import Probe

/-! # The lower median of the progression estimates

The seed space has size q². Each seed contributes its hit count once,
including ties. Take the largest integer threshold attained by strictly
more than half the seeds and apply the same positive scaling as in the
individual estimates. For even sample size this selects the lower median.
-/
namespace E1189.Sampling
open Finset
set_option maxHeartbeats 600000

/-- Number of seeds with at least h hits. -/
def tailCount (n h : ℕ) : ℕ :=
  ((range (modulus n ^ 2)).filter fun r => h ≤ countHits n r).card

/-- The lower median hit count. -/
def middleHits (n : ℕ) : ℕ :=
  Nat.findGreatest (fun h => modulus n ^ 2 / 2 < tailCount n h) (trials n)

/-- The lower median of the estimates over all ordered pairs of seeds. -/
noncomputable def median (n : ℕ) : ℝ :=
  (middleHits n : ℝ) * modulus n /
    ((trials n : ℝ) * ((modulus n / PackedFamily.volume n : ℕ) : ℝ))

theorem middle_spec (n : ℕ) :
    modulus n ^ 2 / 2 < tailCount n (middleHits n) ∧
    tailCount n (middleHits n + 1) ≤ modulus n ^ 2 / 2 := by
  have hm := NeZero.pos (modulus n)
  have hn : 0 < modulus n ^ 2 := pow_pos hm _
  constructor
  · have h0 : modulus n ^ 2 / 2 < tailCount n 0 := by
      simp only [tailCount,Nat.zero_le,filter_true,card_range]
      omega
    exact Nat.findGreatest_spec (P := fun h => modulus n ^ 2 / 2 < tailCount n h)
      (Nat.zero_le _) h0
  by_contra! h
  have hnz : 0 < tailCount n (middleHits n + 1) := (Nat.zero_le _).trans_lt h
  obtain ⟨r,hr⟩ := card_pos.mp hnz
  have ub : countHits n r ≤ trials n :=
    (card_filter_le _ _).trans_eq (card_range _)
  have b : middleHits n + 1 ≤ trials n := (mem_filter.mp hr).2.trans ub
  have hh : middleHits n + 1 ≤ middleHits n :=
    Nat.le_findGreatest (P := fun h => modulus n ^ 2 / 2 < tailCount n h) b h
  omega

private theorem few_bad {n : ℕ} (hn : 10 ≤ n) :
    2 * (exceptional n).card < modulus n ^ 2 := by
  have h : (exceptional n).card * 2^n ≤ modulus n ^ 2 := by
    exact_mod_cast seed_bound hn
  have h' : (exceptional n).card * 4 ≤ modulus n ^ 2 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ n by omega))).trans h
  have hp : 0 < modulus n ^ 2 := pow_pos (NeZero.pos _) _
  omega

private theorem good_bracket {n : ℕ} (hn : 10 ≤ n) :
    (∃ r < modulus n ^ 2, r ∉ exceptional n ∧ countHits n r ≤ middleHits n) ∧
    (∃ r < modulus n ^ 2, r ∉ exceptional n ∧ middleHits n ≤ countHits n r) := by
  have h := few_bad hn
  obtain ⟨lo,hi⟩ := middle_spec n
  constructor
  · by_contra! bad
    let T := (range (modulus n ^ 2)).filter fun r => middleHits n + 1 ≤ countHits n r
    have sub : range (modulus n ^ 2) ⊆ exceptional n ∪ T := by
      intro r hr
      apply mem_union.mpr
      by_cases he : r ∈ exceptional n
      · exact Or.inl he
      exact Or.inr (mem_filter.mpr ⟨hr,bad r (mem_range.mp hr) he⟩)
    have hc := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at hc
    change T.card ≤ modulus n ^ 2 / 2 at hi
    omega
  · by_contra! bad
    have sub : ((range (modulus n ^ 2)).filter fun r => middleHits n ≤ countHits n r)
        ⊆ exceptional n := by
      intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      by_contra hb
      exact (bad r (mem_range.mp hr) hb).not_ge he
    have hc : tailCount n (middleHits n) ≤ (exceptional n).card := card_le_card sub
    omega

theorem median_error {n : ℕ} (hn : 10 ≤ n) :
    |median n / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n := by
  obtain ⟨⟨a,ha,ga,la⟩,⟨b,hb,gb,lb⟩⟩ := good_bracket hn
  have l : sample n a ≤ median n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr la) (by positivity)) (by positivity)
  have u : median n ≤ sample n b :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lb) (by positivity)) (by positivity)
  rw [abs_le]
  exact ⟨(abs_le.mp (sample_error hn ha ga)).1.trans
      (sub_le_sub_right (div_le_div_of_nonneg_right l (Nat.cast_nonneg _)) 1),
    (sub_le_sub_right (div_le_div_of_nonneg_right u (Nat.cast_nonneg _)) 1).trans (abs_le.mp (sample_error hn hb gb)).2⟩

#print axioms middle_spec
#print axioms median_error
end E1189.Sampling
