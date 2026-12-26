import Structure1189

/-!
# An arithmetic score for a representative

A word of length r is an ordered selection of r distinct moduli.
At each step the least remaining point determines the class to remove.
An empty remainder stays empty. The weight counts successful words,
so the increase in its truncated value from length k-1 to length k
detects irreducibility. This uses two lengths and no separate deletion
computations. All subfamilies can choose residues afresh.
-/
namespace E1189.ArithmeticGap
open Finset

def pivot (X : Finset ℕ) := X.min.untopD 0

def remain (d : ℕ) (X : Finset ℕ) :=
  X.filter fun x => x % d ≠ pivot X % d

def weight : ℕ → Finset ℕ → Finset ℕ → ℕ
  | 0, _, X => 1 - X.card
  | r + 1, S, X => ∑ d ∈ S, weight r (S.erase d) (remain d X)

/-- Both word counts fit in the factorial bound. -/
theorem weight_le (r : ℕ) (S X : Finset ℕ) : weight r S X ≤ S.card.factorial := by
  induction r generalizing S X with
  | zero => exact (Nat.sub_le _ _).trans (Nat.factorial_pos _)
  | succ r ih =>
    rw [weight]
    calc
      _ ≤ ∑ _d ∈ S, (S.card - 1).factorial := sum_le_sum fun d hd => by
        simpa only [card_erase_of_mem hd] using ih (S.erase d) (remain d X)
      _ ≤ S.card.factorial := by
        rw [sum_const, smul_eq_mul]
        cases S.card with
        | zero => simp
        | succ j => rw [Nat.factorial_succ, Nat.add_sub_cancel]

theorem weight_pos {r : ℕ} {S : Finset ℕ} (hr : r ≤ S.card) (X : Finset ℕ) :
    0 < weight r S X ↔ ∃ T ⊆ S, T.card ≤ r ∧
      ∃ a : ℕ → ℤ, ∀ x ∈ X, ∃ d ∈ T, (x : ℤ) ≡ a d [ZMOD (d : ℤ)] := by
  induction r generalizing S X with
  | zero =>
    rw [weight]
    constructor
    · intro hp
      have hx : X = ∅ := card_eq_zero.mp (by omega)
      exact ⟨∅,empty_subset _,by simp,fun _ => 0,by simp [hx]⟩
    rintro ⟨T,_,ht,a,ha⟩
    have ht' : T = ∅ := card_eq_zero.mp (by omega)
    have hx : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      simpa [ht'] using ha x hx
    simp [hx]
  | succ r ih =>
    rw [weight, sum_pos_iff]
    have hc (d : ℕ) (hd : d ∈ S) : r ≤ (S.erase d).card := by
      rw [card_erase_of_mem hd]
      omega
    constructor
    · rintro ⟨d,hd,hs⟩
      obtain ⟨T,hT,ht,a,ha⟩ := (ih (hc d hd) _).mp hs
      refine ⟨insert d T,insert_subset hd (hT.trans (erase_subset _ _)),
        (card_insert_le _ _).trans (Nat.succ_le_succ ht),
        fun e => if e = d then (pivot X : ℤ) else a e,fun x hx => ?_⟩
      by_cases eq : x % d = pivot X % d
      · refine ⟨d,mem_insert_self _ _,?_⟩
        simp only [if_true,Int.ModEq,← Int.natCast_emod,eq]
      obtain ⟨e,he,hit⟩ := ha x (mem_filter.mpr ⟨hx,eq⟩)
      exact ⟨e,mem_insert_of_mem he, by simpa only [if_neg (mem_erase.mp (hT he)).1] using hit⟩
    rintro ⟨T,hT,ht,a,ha⟩
    rcases X.eq_empty_or_nonempty with rfl|hx
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨d,hd,(ih (hc d hd) _).mpr ⟨∅,empty_subset _,by simp,fun _ => 0,by simp [remain]⟩⟩
    have hp : pivot X ∈ X := by rw [pivot,← coe_min' hx,WithTop.untopD_coe]; exact min'_mem _ _
    obtain ⟨d,hd,hdx⟩ := ha _ hp
    refine ⟨d,hT hd,(ih (hc _ (hT hd)) _).mpr ⟨T.erase d,erase_subset_erase _ hT,
      by rw [card_erase_of_mem hd]; omega,a,fun x hm => ?_⟩⟩
    obtain ⟨hm,hne⟩ := mem_filter.mp hm
    obtain ⟨e,he,hit⟩ := ha x hm
    refine ⟨e,mem_erase.mpr ⟨?_,he⟩,hit⟩
    rintro rfl
    apply hne
    simpa only [Int.ModEq,← Int.natCast_emod,Int.natCast_inj] using hit.trans hdx.symm

theorem on_period {S : Finset ℕ} {N r : ℕ} (hN : 0 < N) (hd : ∀ d ∈ S, d ∣ N)
    (hr : r ≤ S.card) :
    0 < weight r S (range N) ↔ ∃ T ⊆ S, T.card ≤ r ∧ Covers T := by
  rw [weight_pos hr]
  constructor
  · rintro ⟨T,hT,ht,a,ha⟩
    refine ⟨T,hT,ht,a,fun x => ?_⟩
    have hp : (0:ℤ) < N := by omega
    have hm := Int.emod_nonneg x hp.ne'
    have hl := Int.emod_lt_of_pos x hp
    obtain ⟨d,hdT,hit⟩ := ha (x % (N:ℤ)).toNat (mem_range.mpr (by omega))
    refine ⟨d,hdT,?_⟩
    have hdiv : (d:ℤ) ∣ ↑N := Int.natCast_dvd_natCast.mpr (hd d (hT hdT))
    unfold Int.ModEq at *
    rwa [Int.toNat_of_nonneg hm,Int.emod_emod_of_dvd x hdiv] at hit
  rintro ⟨T,hT,ht,a,ha⟩
  exact ⟨T,hT,ht,a,fun x _ => ha x⟩

private theorem list_bound (ps : List ℕ) :
    ps.prod ≤ 2 ^ (ps.map fun p => p - 1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (by have := Nat.lt_two_pow_self (n := p - 1); omega) ih

theorem period_bound {S : Finset ℕ} (h : Irred S) :
    S.lcm id ≤ 2 ^ (S.card - 1) := by
  have hN : S.lcm id ≠ 0 :=
    lcm_ne_zero_iff.mpr fun d hd => (Nat.zero_lt_one.trans (h.1 d hd)).ne'
  have le := list_bound (S.lcm id).primeFactorsList
  rw [Nat.prod_primeFactorsList hN] at le
  exact le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Strict.charge_le h))

/-- The difference of two truncated word counts. The leading factor
vanishes for excessive periods and the range never exceeds 2^(k-1). -/
def score (S : Finset ℕ) : ℕ :=
  let N := S.lcm id
  let cap := 2 ^ (S.card - 1)
  let X := range (min N cap)
  (1 - (N - cap)) * (min 1 (weight S.card S X) - min 1 (weight (S.card-1) S X))

open scoped Classical in
theorem score_eq {S : Finset ℕ} (hv : Valid S) :
    score S = if Irred S then 1 else 0 := by
  unfold score
  dsimp only
  by_cases hx : S.lcm id ≤ 2 ^ (S.card-1)
  · rw [Nat.sub_eq_zero_of_le hx, Nat.sub_zero, one_mul, min_eq_left hx]
    have hN : 0 < S.lcm id := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
      fun d hd => (Nat.zero_lt_one.trans (hv d hd)).ne')
    have hd (d : ℕ) (h : d ∈ S) : d ∣ S.lcm id := dvd_lcm h
    have hf := on_period hN hd (le_refl S.card)
    have he := on_period hN hd (Nat.sub_le S.card 1)
    by_cases h : Irred S
    · rw [if_pos h]
      have hf' := hf.mpr ⟨S,Subset.rfl,le_rfl,h.2.1⟩
      have h0 : 0 < S.card := by
        obtain ⟨a,ha⟩ := h.2.1
        obtain ⟨d,hd,_⟩ := ha 0
        exact card_pos.mpr ⟨d,hd⟩
      have he' : ¬ 0 < weight (S.card-1) S (range (S.lcm id)) := by
        intro ht
        obtain ⟨T,sub,small,cov⟩ := he.mp ht
        exact h.2.2 T (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun e => by rw [e] at small; omega⟩) cov
      omega
    rw [if_neg h]
    by_cases hf' : 0 < weight S.card S (range (S.lcm id))
    · obtain ⟨T,sub,_,cov⟩ := hf.mp hf'
      have hc : Covers S := mono sub cov
      have he' : 0 < weight (S.card-1) S (range (S.lcm id)) := by
        by_contra hn
        refine h ⟨hv,hc,fun U hu huc => ?_⟩
        exact hn (he.mpr ⟨U,hu.1,by have := card_lt_card hu; omega,huc⟩)
      omega
    omega
  · have hi : ¬ Irred S := fun h => hx (period_bound h)
    rw [if_neg hi, Nat.sub_eq_zero_of_le (show 1 ≤ S.lcm id - 2 ^ (S.card-1) by omega),zero_mul]

#print axioms score_eq
#print axioms weight_le
#print axioms on_period

end E1189.ArithmeticGap
