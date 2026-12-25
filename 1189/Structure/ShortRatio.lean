import ShortReal
import ShortOrder

/-! A divisor-count cutoff for the exceptional subfamily. The significance of
the cutoff depends on the lower bound b supplied. The finite conclusion bounds
the *absolute* exceptional count by b(n)/2^n, including truncation to integers. -/

noncomputable section
namespace E1189.Short
open Finset Filter Topology
open scoped Classical

private theorem pack_family {n : ℕ} {S : Finset ℕ}
    (hs : S ∈ familyAt n (maxValue n)) : Packed n (Nat.log 2 n) S := by
  obtain ⟨irr,eq,_⟩ := familyAt_spec.mp hs
  rw [← eq]
  exact packed irr _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem total_upper (n : ℕ) :
    (numberOfSets n : ℝ) ≤ Real.exp ((3*(n:ℝ)+3*n*(Nat.log 2 n)) * Real.log ((n:ℝ)+2) +
      ∑ j : Fin n, (Envelope.value (n+1) (j.val+1) + Envelope.error (n+1) 2)) :=
  packed_real (F := familyAt n (maxValue n)) fun _ hs => pack_family hs

theorem small_lcm_iff {S : Finset ℕ} (v : Valid S) (D : ℕ) :
    (S.lcm id).divisors.card ≤ D ↔
      ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D := by
  have hn : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
    fun _ hd => (lt_trans Nat.zero_lt_one (v _ hd)).ne'
  constructor
  · exact fun h => ⟨S.lcm id,hn,fun d hd => Nat.mem_divisors.mpr
      ⟨dvd_lcm (f := id) hd,hn⟩,h⟩
  · rintro ⟨N,hN,hs,h⟩
    have dv : S.lcm id ∣ N := lcm_dvd fun _ hd => Nat.dvd_of_mem_divisors (hs hd)
    exact (card_le_card (Nat.divisors_subset_of_dvd hN dv)).trans h

def upper_capped (n L D : ℕ) :=
  (n+2)^(3*n+3*n*L) * ∏ j : Fin n, min (budgetMax n (j.val+1)) D

def large (n D : ℕ) :=
  (familyAt n (maxValue n)).filter fun S => D < (S.lcm id).divisors.card

theorem mem_large {S : Finset ℕ} {n D : ℕ} :
    S ∈ large n D ↔ Irred S ∧ S.card = n ∧
      ¬ ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D := by
  constructor
  · intro hs
    obtain ⟨hs,gt⟩ := mem_filter.mp hs
    obtain ⟨irr,eq,_⟩ := familyAt_spec.mp hs
    exact ⟨irr,eq,fun hex => gt.not_ge ((small_lcm_iff irr.1 D).mpr hex)⟩
  · rintro ⟨irr,eq,nh⟩
    exact mem_filter.mpr ⟨familyAt_spec.mpr ⟨irr,eq,universal_bound n S irr eq⟩,
      lt_of_not_ge fun le => nh ((small_lcm_iff irr.1 D).mp le)⟩

theorem large_le (n D : ℕ) : (large n D).card ≤ numberOfSets n := card_filter_le _ _

theorem total_upper_capped (n D : ℕ) :
    numberOfSets n - (large n D).card ≤ upper_capped n (Nat.log 2 n) D := by
  let F := familyAt n (maxValue n)
  let small := F.filter fun S => ¬ D < (S.lcm id).divisors.card
  have eq : (large n D).card + small.card = numberOfSets n :=
    card_filter_add_card_filter_not (s := F) (fun S => D < (S.lcm id).divisors.card)
  have bd (S) (hs : S ∈ small) : ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    exact (small_lcm_iff (familyAt_spec.mp hs).1.1 D).mp (le_of_not_gt hn)
  apply le_trans _ (packed_upper_capped (n := n) (L := Nat.log 2 n)
    (fun _ hs => pack_family (mem_filter.mp hs).1) bd)
  rw [← eq,Nat.add_sub_cancel_left]

def cutoff (b : ℕ → ℕ) (n : ℕ) :=
  Nat.findGreatest (fun D => upper_capped n (Nat.log 2 n) D * 2^n ≤ b n) (2^(n+1))

def tally (b : ℕ → ℕ) (n : ℕ) := (large n (cutoff b n)).card

theorem le_cutoff {b : ℕ → ℕ} {n D : ℕ} (h : D ≤ 2^(n+1))
    (hd : upper_capped n (Nat.log 2 n) D * 2^n ≤ b n) : D ≤ cutoff b n :=
  Nat.le_findGreatest h hd

theorem cutoff_le (b : ℕ → ℕ) (n : ℕ) : cutoff b n ≤ 2^(n+1) :=
  Nat.findGreatest_le _

theorem cutoff_spec (b : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    upper_capped n (Nat.log 2 n) (cutoff b n) * 2^n ≤ b n := by
  have zero : upper_capped n (Nat.log 2 n) 0 = 0 := by
    simp [upper_capped,hn.ne']
  exact Nat.findGreatest_spec
    (P := fun D => upper_capped n (Nat.log 2 n) D * 2^n ≤ b n)
    (Nat.zero_le (2^(n+1))) (by simp [zero])

theorem tally_bound (b : ℕ → ℕ) (n : ℕ) :
    (numberOfSets n - tally b n) * 2^n ≤ b n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have hz : numberOfSets 0 = 0 := by
      change (familyAt 0 (maxValue 0)).card = 0
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      obtain ⟨irr,eq,_⟩ := familyAt_spec.mp hs
      obtain ⟨_,cover⟩ := irr.2.1
      obtain ⟨d,hd,_⟩ := cover 0
      exact (card_pos.mpr ⟨d,hd⟩).ne' eq
    simp [hz]
  · exact (Nat.mul_le_mul_right _ (total_upper_capped n (cutoff b n))).trans (cutoff_spec b hn)

theorem tally_error (b : ℕ → ℕ) (hb : ∀ n, b n ≤ numberOfSets n) (n : ℕ) :
    numberOfSets n - tally b n ≤ numberOfSets n / 2^n :=
  (Nat.le_div_iff_mul_le (by positivity)).mpr ((tally_bound b n).trans (hb n))

theorem total_pos {n : ℕ} (hn : 5 ≤ n) : 0 < numberOfSets n := by
  obtain ⟨S,irr,eq,_⟩ := (exact_minimum n hn).1
  change 0 < (familyAt n (maxValue n)).card
  exact card_pos.mpr ⟨S,familyAt_spec.mpr ⟨irr,eq,universal_bound n S irr eq⟩⟩

theorem tally_ratio (b : ℕ → ℕ) (hb : ∀ n, b n ≤ numberOfSets n) {n : ℕ} (hn : 5 ≤ n) :
    1 - (1/2 : ℝ)^n ≤ (tally b n : ℝ) / numberOfSets n ∧
      (tally b n : ℝ) / numberOfSets n ≤ 1 := by
  have hpos : 0 < (numberOfSets n : ℝ) := Nat.cast_pos.mpr (total_pos hn)
  have hle : tally b n ≤ numberOfSets n := large_le _ _
  have hsmall : (↑(numberOfSets n - tally b n) : ℝ) ≤ ↑(numberOfSets n) / ↑(2^n : ℕ) :=
    (Nat.cast_le.mpr (tally_error b hb n)).trans Nat.cast_div_le
  rw [Nat.cast_sub hle,Nat.cast_pow,Nat.cast_ofNat] at hsmall
  refine ⟨(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_⟩
  · rw [one_div_pow,sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  · rw [one_mul]
    exact Nat.cast_le.mpr hle

theorem tally_limit (b : ℕ → ℕ) (hb : ∀ n, b n ≤ numberOfSets n) :
    Tendsto (fun n => (tally b n : ℝ) / numberOfSets n) atTop (𝓝 1) := by
  have lo : Tendsto (fun n : ℕ => 1 - (1/2 : ℝ)^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    ((eventually_ge_atTop 5).mono fun _ hn => (tally_ratio b hb hn).1)
    ((eventually_ge_atTop 5).mono fun _ hn => (tally_ratio b hb hn).2)

#print axioms total_upper
#print axioms total_upper_capped
#print axioms tally_error
#print axioms tally_limit

end E1189.Short
