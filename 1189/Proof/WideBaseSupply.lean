import Synthesis
import Mathlib.Data.Finset.Sort

namespace E1189.Construct.Data.WideBase
open Finset Chain Chain.Digits
set_option exponentiation.threshold 3500
set_option maxHeartbeats 1200000
variable {E : Finset ℕ} {u Y n z v : ℕ}

/-- The full list of permitted primes, in decreasing order. -/
def ns (E : Finset ℕ) (Y : ℕ) : List ℕ :=
  ((Icc 1 Y).filter (fun p => p.Prime ∧ p ∉ E)).sort (· ≥ ·)

def expo (Y n : ℕ) := Nat.log n (2*Y)

theorem mem_ns : n ∈ ns E Y ↔ n.Prime ∧ n ≤ Y ∧ n ∉ E := by
  rw [ns,mem_sort,mem_filter,mem_Icc]
  exact ⟨fun ⟨⟨_,le⟩,pr,ne⟩ => ⟨pr,le,ne⟩,
    fun ⟨pr,le,ne⟩ => ⟨⟨pr.pos,le⟩,pr,ne⟩⟩

theorem order (E : Finset ℕ) (Y : ℕ) : (ns E Y).Pairwise (· > ·) :=
  (sortedGT_sort _).pairwise

theorem length_le (E : Finset ℕ) (Y : ℕ) : (ns E Y).length ≤ Y := by
  rw [ns,length_sort]
  exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)

/-- Every power of a prime dividing v is within the allocated exponent. -/
theorem dvd_aux {ps : List ℕ} (hv : 0 < v) (le : v ≤ 2*Y)
    (found : ∀ p, p.Prime → p ∣ v → p ∈ ps) :
    v ∣ D (expo Y) ps := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  by_cases h : j = 0
  · simp [h]
  have pd : p ∣ v := dvd_trans (dvd_pow_self _ h) hj
  have exp : j ≤ expo Y p := by
    by_contra! gt
    have large : 2*Y < p^(expo Y p+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    exact (not_lt_of_ge ((Nat.le_of_dvd hv (dvd_trans (Nat.pow_dvd_pow _ gt) hj)).trans le)) large
  exact dvd_trans (Nat.pow_dvd_pow _ exp) (top_dvd _ (found p hp pd))

theorem dvd (hv : 0 < v) (le : v ≤ Y) (avoid : ∀ p ∈ E, ¬ p ∣ v) :
    v ∣ D (expo Y) (ns E Y) := by
  refine dvd_aux hv (by omega) ?_
  intro p hp pd
  exact mem_ns.mpr ⟨hp,(Nat.le_of_dvd hv pd).trans le,fun h => avoid _ h pd⟩

theorem dvd_previous (hn : n ≤ Y) (hv : 0 < v) (le : v ≤ 2*n)
    (avoid : ∀ p ∈ E, ¬ p ∣ v) (small : ∀ p, p.Prime → p ∣ v → p < n) :
    v ∣ D (expo Y) ((ns E Y).filter (· < n)) := by
  refine dvd_aux hv (by omega) ?_
  intro p hp pd
  have lt := small _ hp pd
  exact List.mem_filter.mpr ⟨mem_ns.mpr ⟨hp,lt.le.trans hn,fun h => avoid _ h pd⟩,
    decide_eq_true lt⟩

def blocked (E : Finset ℕ) (z : ℕ) := E.biUnion (multiplesTo z)

theorem blocked_le (card : E.card ≤ 358) (big : ∀ p ∈ E, 100000 ≤ p) (z : ℕ) :
    (blocked E z).card ≤ 358 * (z / 100000) := by
  unfold blocked
  apply card_biUnion_le.trans
  refine le_trans (sum_le_card_nsmul _ _ (z/100000) ?_) ?_
  · intro p hp
    exact card_image_le.trans ((card_range _).le.trans (Nat.div_le_div_left (big _ hp) (by decide)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ card

theorem supply (card : E.card ≤ 358) (big : ∀ p ∈ E, 100000 ≤ p) (le : z ≤ Y) :
    z ≤ (available (expo Y) (ns E Y) z).card + 358 * (z/100000) := by
  have sub : Icc 1 z ⊆ available (expo Y) (ns E Y) z ∪ blocked E z := by
    intro v hv
    obtain ⟨pos,sz⟩ := mem_Icc.mp hv
    apply mem_union.mpr
    by_cases h : ∀ p ∈ E, ¬ p ∣ v
    · exact Or.inl (mem_available.mpr ⟨pos,sz,dvd pos (sz.trans le) h⟩)
    · push Not at h
      obtain ⟨p,ep,pv⟩ := h
      exact Or.inr (mem_biUnion.mpr ⟨p,ep,multiple_mem pos sz pv⟩)
  have h := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (blocked_le card big z) _))
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at h

theorem half (card : E.card ≤ 358) (big : ∀ p ∈ E, 100000 ≤ p) (le : z ≤ Y) :
    z ≤ 2 * (available (expo Y) (ns E Y) z).card := by
  have := supply card big le
  omega

#print axioms dvd
#print axioms half
end E1189.Construct.Data.WideBase
