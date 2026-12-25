import Exact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting covering assignments by inclusion–exclusion

The signed sum uses only the moduli and the incidence of residues in
subsets of a test set. It counts assignments with one representative
in the standard range for each modulus. No search routine is used.
-/

namespace E1189.Incidence
open Finset

/-- Each element records one residue in [0,d) for each modulus d. -/
def assignments (S : Finset ℕ) : Finset (∀ d, d ∈ S → ℕ) :=
  S.pi fun d => range d

/-- The test points missed by an assignment. -/
def misses {S : Finset ℕ} (X : Finset ℕ) (a : ∀ d, d ∈ S → ℕ) : Finset ℕ :=
  X.filter fun x => ∀ d, ∀ hd : d ∈ S, x%d ≠ a d hd

/-- The normalized assignments that cover every point of X. -/
def successful (S X : Finset ℕ) :=
  (assignments S).filter fun a => misses X a = ∅

/-- The signed incidence sum, computed without listing assignments. -/
def count (S X : Finset ℕ) : ℤ :=
  ∑ T ∈ X.powerset, (-1 : ℤ)^T.card *
    ∏ d ∈ S, ((d : ℤ) - ((T.image fun x => x % d).card : ℤ))

variable {S X T : Finset ℕ}

/-- To miss every point in T, choose for each d a residue outside
the image of T modulo d. These choices are independent. -/
theorem avoid_eq (hT : T ⊆ X) :
    ((assignments S).filter fun a => T ⊆ misses X a) =
      S.pi (fun d => range d \ T.image (fun x => x%d)) := by
  classical
  ext a
  rw [mem_filter,mem_pi]
  constructor
  · rintro ⟨ha,hm⟩ d hd
    refine mem_sdiff.mpr ⟨mem_pi.mp ha d hd,?_⟩
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (mem_filter.mp (hm hx)).2 d hd he
  · intro h
    refine ⟨mem_pi.mpr (fun d hd => (mem_sdiff.mp (h d hd)).1),?_⟩
    intro x hx
    refine mem_filter.mpr ⟨hT hx,fun d hd he => ?_⟩
    exact (mem_sdiff.mp (h d hd)).2 (mem_image.mpr ⟨x,hx,he⟩)

theorem avoid_card (hv : Valid S) (hT : T ⊆ X) :
    (((assignments S).filter fun a => T ⊆ misses X a).card : ℤ) =
      ∏ d ∈ S, ((d : ℤ) - ((T.image fun x => x%d).card : ℤ)) := by
  rw [avoid_eq hT,card_pi,Nat.cast_prod]
  refine prod_congr rfl (fun d hd => ?_)
  have sub : T.image (fun x => x%d) ⊆ range d := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (lt_trans Nat.zero_lt_one (hv d hd)))
  rw [card_sdiff_of_subset sub,Int.natCast_sub (card_le_card sub),card_range]

/-- For a fixed assignment, the alternating sum over subsets of the
missed points is one exactly when it misses no points. -/
theorem cancel {U : Finset ℕ} (hU : U ⊆ X) :
    (∑ T ∈ X.powerset, if T ⊆ U then (-1 : ℤ)^T.card else 0) =
      if U = ∅ then 1 else 0 := by
  have he : (X.powerset.filter fun T => T ⊆ U) = U.powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans hU,h⟩⟩
  rw [← sum_filter,he]
  have h := prod_one_add (f:=fun _ : ℕ => (-1 : ℤ)) U
  simp only [prod_const] at h
  rw [← h]
  by_cases emp : U = ∅
  · simp [emp]
  · have hp : U.card ≠ 0 := fun eq => emp (card_eq_zero.mp eq)
    simp [emp,hp]

/-- Inclusion–exclusion counts exactly the successful assignments on
any finite test set, whether or not that test set is a full period. -/
theorem count_eq_card (hv : Valid S) (X : Finset ℕ) :
    count S X = ((successful S X).card : ℤ) := by
  unfold count
  calc
    _ = ∑ T ∈ X.powerset, ∑ a ∈ assignments S,
          if T ⊆ misses X a then (-1 : ℤ)^T.card else 0 := by
      refine sum_congr rfl (fun T hT => ?_)
      rw [← avoid_card hv (mem_powerset.mp hT),← sum_filter,sum_const,
        nsmul_eq_mul,mul_comm]
    _ = ∑ a ∈ assignments S, if misses X a = ∅ then (1 : ℤ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => cancel (filter_subset _ _))
    _ = _ := sum_boole _ _

theorem count_bounds (hv : Valid S) (X : Finset ℕ) :
    0 ≤ count S X ∧ count S X ≤ ∏ d ∈ S, (d : ℤ) := by
  rw [count_eq_card hv]
  have h : (successful S X).card ≤ (assignments S).card := card_le_card (filter_subset _ _)
  rw [assignments,card_pi] at h
  simp only [card_range] at h
  rw [← Nat.cast_prod (fun d => d)]
  omega


/-- Extend an assignment by zero away from the specified moduli. -/
def extend (a : ∀ d, d ∈ S → ℕ) (d : ℕ) : ℤ :=
  if hd : d ∈ S then (a d hd : ℤ) else 0

/-- A single test over a whole common period is equivalent to covering
every integer, for the very same normalized assignment. -/
theorem successful_iff {L : ℕ} (hL : 0 < L) (hd : ∀ d ∈ S, d ∣ L)
    {a : ∀ d, d ∈ S → ℕ} (ha : a ∈ assignments S) :
    a ∈ successful S (range L) ↔
      ∀ x : ℤ, ∃ d ∈ S, x ≡ extend a d [ZMOD (d : ℤ)] := by
  have eq (d : ℕ) (h : d ∈ S) : extend a d % (d:ℤ) = (a d h : ℤ) := by
    have hl := mem_range.mp (mem_pi.mp ha d h)
    rw [extend,dif_pos h,← Int.natCast_emod,Nat.mod_eq_of_lt hl]
  rw [successful,mem_filter,and_iff_right ha]
  constructor
  · intro h x
    have hp : (0 : ℤ) < L := by omega
    have hm := Int.emod_nonneg x hp.ne'
    have hl := Int.emod_lt_of_pos x hp
    let y := (x % (L:ℤ)).toNat
    have hy : y ∈ range L := mem_range.mpr (by unfold y; omega)
    have hit : ∃ d, ∃ hd : d ∈ S, y%d = a d hd := by
      by_contra hn
      have hy' : y ∈ misses (range L) a :=
        mem_filter.mpr ⟨hy,fun d hd he => hn ⟨d,hd,he⟩⟩
      rw [h] at hy'
      exact notMem_empty y hy'
    obtain ⟨d,hds,he⟩ := hit
    refine ⟨d,hds,?_⟩
    have hi := Int.ofNat_inj.mpr he
    have hdiv : (d : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (hd d hds)
    rw [Int.natCast_emod,show (y:ℤ) = x % (L:ℤ) from Int.toNat_of_nonneg hm,
      Int.emod_emod_of_dvd x hdiv] at hi
    exact hi.trans (eq d hds).symm
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨d,hds,hit⟩ := h x
    apply (mem_filter.mp hx).2 d hds
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,← eq d hds]
    exact hit

/-- Positivity of the signed sum detects coverability exactly. -/
theorem count_pos_iff {L : ℕ} (hv : Valid S) (hL : 0 < L) (hd : ∀ d ∈ S, d ∣ L) :
    0 < count S (range L) ↔ Covers S := by
  rw [count_eq_card hv,Int.natCast_pos,card_pos]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨extend a,(successful_iff hL hd (mem_filter.mp ha).1).mp ha⟩
  · rintro ⟨b,hb⟩
    let a : ∀ d, d ∈ S → ℕ := fun d _ => (b d % (d:ℤ)).toNat
    have pos (d : ℕ) (h : d ∈ S) : (0:ℤ) < d := by have := hv d h; omega
    have ha : a ∈ assignments S := by
      refine mem_pi.mpr (fun d h => mem_range.mpr ?_)
      have hp := pos d h
      have := Int.emod_lt_of_pos (b d) hp
      unfold a
      omega
    refine ⟨a,(successful_iff hL hd ha).mpr ?_⟩
    intro x
    obtain ⟨d,hds,hit⟩ := hb x
    refine ⟨d,hds,?_⟩
    have hm := Int.emod_nonneg (b d) (pos d hds).ne'
    unfold Int.ModEq
    rw [extend,dif_pos hds]
    unfold a
    rw [Int.toNat_of_nonneg hm,Int.emod_emod]
    exact hit

#print axioms count_eq_card
#print axioms count_bounds
#print axioms count_pos_iff

end E1189.Incidence
