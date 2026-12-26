import Structure1189

/-!
A first-gap search for covering assignments. One of the remaining moduli
must hit the first uncovered point, and this forces its residue. Test the
whole set and each deletion independently, on the same period.
-/
namespace E1189.FirstGap
open Finset

/-- Search in order of the first uncovered point. The depth bound is the
number of remaining moduli. -/
def search : ℕ → Finset ℕ → Finset ℕ → Bool
  | 0, _, X => decide (X = ∅)
  | r+1, S, X =>
    if h : X.Nonempty then
      decide (∃ d ∈ S, search r (S.erase d)
        (X.filter fun x => x % d ≠ X.min' h % d) = true)
    else true

theorem search_spec (r : ℕ) (S X : Finset ℕ) (hr : S.card = r) :
    search r S X = true ↔
      ∃ a : ℕ → ℤ, ∀ x ∈ X, ∃ d ∈ S, (x : ℤ) ≡ a d [ZMOD (d : ℤ)] := by
  induction r generalizing S X with
  | zero =>
    have hS := card_eq_zero.mp hr
    subst S
    rw [search, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp⟩
    · rintro ⟨a,ha⟩
      exact eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using ha x hx
  | succ r ih =>
    rw [search]
    by_cases h : X.Nonempty
    · rw [dif_pos h, decide_eq_true_eq]
      have hc (d : ℕ) (hd : d ∈ S) : (S.erase d).card = r := by
        rw [card_erase_of_mem hd, hr, Nat.add_sub_cancel]
      constructor
      · rintro ⟨d, hd, hs⟩
        obtain ⟨a,ha⟩ := (ih _ _ (hc d hd)).mp hs
        refine ⟨fun e => if e = d then (X.min' h : ℤ) else a e, fun x hx => ?_⟩
        by_cases eq : x % d = X.min' h % d
        · refine ⟨d, hd, ?_⟩
          simp only [if_true, Int.ModEq, ← Int.natCast_emod, eq]
        · obtain ⟨e, he, hit⟩ := ha x (mem_filter.mpr ⟨hx,eq⟩)
          refine ⟨e, mem_of_mem_erase he, ?_⟩
          simpa only [if_neg (mem_erase.mp he).1] using hit
      · rintro ⟨a,ha⟩
        obtain ⟨d,hd,hdx⟩ := ha _ (X.min'_mem h)
        refine ⟨d, hd, (ih _ _ (hc d hd)).mpr ⟨a, ?_⟩⟩
        intro x hx
        obtain ⟨hx,ne⟩ := mem_filter.mp hx
        obtain ⟨e,he,hit⟩ := ha x hx
        refine ⟨e, mem_erase.mpr ⟨?_, he⟩, hit⟩
        rintro rfl
        apply ne
        have congr := hit.trans hdx.symm
        simpa only [Int.ModEq, ← Int.natCast_emod, Int.natCast_inj] using congr
    · rw [dif_neg h]
      exact iff_of_true rfl ⟨fun _ => 0, fun x hx => (h ⟨x,hx⟩).elim⟩

theorem on_period {S : Finset ℕ} {N : ℕ} (hN : 0 < N) (hd : ∀ d ∈ S, d ∣ N) :
    search S.card S (range N) = true ↔ Covers S := by
  rw [search_spec _ _ _ rfl]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun x => ?_⟩
    have hp : (0 : ℤ) < N := by omega
    have hm := Int.emod_nonneg x hp.ne'
    have hl := Int.emod_lt_of_pos x hp
    obtain ⟨d,hdS,hit⟩ := ha (x % (N : ℤ)).toNat (mem_range.mpr (by omega))
    refine ⟨d,hdS,?_⟩
    have hdiv : (d : ℤ) ∣ ↑N := Int.natCast_dvd_natCast.mpr (hd d hdS)
    unfold Int.ModEq at *
    rwa [Int.toNat_of_nonneg hm, Int.emod_emod_of_dvd x hdiv] at hit
  · rintro ⟨a,ha⟩
    exact ⟨a, fun x _ => ha x⟩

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

/-- Reject excessive periods before forming any array of uncovered points. -/
def test (S : Finset ℕ) : Bool :=
  let N := S.lcm id
  if N ≤ 2 ^ (S.card - 1) then
    search S.card S (range N) &&
      decide (∀ d ∈ S, search (S.erase d).card (S.erase d) (range N) ≠ true)
  else false

theorem test_spec {S : Finset ℕ} (hv : Valid S) : test S = true ↔ Irred S := by
  have hN : S.lcm id ≠ 0 :=
    lcm_ne_zero_iff.mpr fun d hd => (Nat.zero_lt_one.trans (hv d hd)).ne'
  have hd (d : ℕ) (h : d ∈ S) : d ∣ S.lcm id := dvd_lcm h
  have erased (e : ℕ) := on_period (Nat.pos_of_ne_zero hN)
    (S := S.erase e) (fun d h => hd d (mem_of_mem_erase h))
  unfold test
  dsimp only
  split
  · rw [Bool.and_eq_true, decide_eq_true_eq, on_period (Nat.pos_of_ne_zero hN) hd,
      Irred, deletion, and_iff_right hv]
    simp only [ne_eq, erased]
  · rename_i hlarge
    exact iff_of_false (by decide) (fun hi => hlarge (period_bound hi))

end E1189.FirstGap
