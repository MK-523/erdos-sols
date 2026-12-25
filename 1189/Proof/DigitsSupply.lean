import Digits

/-!
# Producing the multiplier sets instead of assuming them

Each digit may use the same multipliers as every other digit of the
same radix. Choose n-1 admissible multipliers through 2n while retaining
every admissible positive integer below n. This retains the prescribed
first-digit contribution to the reciprocal sum.
-/

namespace E1189.Chain.Digits
open Finset
variable (e : ℕ → ℕ) (ns : List ℕ)

def candidates (n : ℕ) :=
  ((range (2*n+1)).erase 0).filter fun u => u ∣ D e (ns.filter (· < n))

def prefixSet (n : ℕ) :=
  ((range n).erase 0).filter fun u => u ∣ D e (ns.filter (· < n))

def baseline : ℚ := first (fun n _ => prefixSet e ns n) ns

theorem prefix_subset (n : ℕ) : prefixSet e ns n ⊆ candidates e ns n := by
  intro u hu
  obtain ⟨h,hdiv⟩ := mem_filter.mp hu
  obtain ⟨nz,small⟩ := mem_erase.mp h
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_range.mpr (by
    have := mem_range.mp small
    omega)⟩,hdiv⟩

theorem prefix_small {n : ℕ} (hn : 1 < n) : (prefixSet e ns n).card ≤ n-1 := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < n)),card_range]

theorem select (n : ℕ) (hn : 1 < n) (enough : n-1 ≤ (candidates e ns n).card) :
    ∃ U : Finset ℕ, prefixSet e ns n ⊆ U ∧ U ⊆ candidates e ns n ∧ U.card = n-1 :=
  exists_subsuperset_card_eq (prefix_subset e ns n) (prefix_small e ns hn) enough

variable {e ns}

theorem first_mono {a b : ℕ → ℕ → Finset ℕ}
    (h : ∀ n ∈ ns, a n 0 ⊆ b n 0) : first a ns ≤ first b ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [first,first]
    apply add_le_add (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact sum_le_sum_of_subset_of_nonneg (h n List.mem_cons_self)
      (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))

/-- Produce actual moduli from the finite supply of eligible divisors
through 2n. Only that supply and basic prime/range hypotheses are needed.
The period, cardinality and reciprocal lower bound use the same list. -/
theorem build {Y : ℕ} (ord : ns.Pairwise (· > ·))
    (prime : ∀ n ∈ ns, Nat.Prime n)
    (exps : ∀ n ∈ ns, 0 < e n)
    (bound : ∀ n ∈ ns, n ^ e n ≤ Y)
    (enough : ∀ n ∈ ns, n-1 ≤ (candidates e ns n).card) :
    ∃ mult : ℕ → ℕ → Finset ℕ,
      Ready e mult ns ∧
      Base (D e ns) (moduli e mult ns) ∧
      (moduli e mult ns).card = count e ns ∧
      (∀ x ∈ moduli e mult ns, x ≤ 2*Y^2) ∧
      baseline e ns ≤ reciprocal (moduli e mult ns) := by
  classical
  have sel (n : ℕ) : ∃ U : Finset ℕ, n ∈ ns →
      prefixSet e ns n ⊆ U ∧ U ⊆ candidates e ns n ∧ U.card = n-1 := by
    by_cases hn : n ∈ ns
    · obtain ⟨U,h⟩ := select e ns n (prime _ hn).one_lt (enough _ hn)
      exact ⟨U,fun _ => h⟩
    · exact ⟨∅,fun h => (hn h).elim⟩
  choose U hU using sel
  let mult := fun n (_ : ℕ) => U n
  have ready : Ready e mult ns := by
    apply ready_of_primes ord prime exps
    · exact fun n hn _ _ => (hU n hn).2.2
    · intro n hn j _ u hu
      exact (mem_filter.mp ((hU n hn).2.1 hu)).2
  refine ⟨mult,ready,ready.base,ready.card,ready.height_of_size bound ?_,?_⟩
  · intro n hn _ _ u hu
    have hu' := (mem_filter.mp ((hU n hn).2.1 hu)).1
    exact Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hu').2)
  · exact (first_mono (a:=fun n _ => prefixSet e ns n) (b:=mult)
        (fun n hn => (hU n hn).1)).trans ready.mass_lower

#print axioms build
end E1189.Chain.Digits

