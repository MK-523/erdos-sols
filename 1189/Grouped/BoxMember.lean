import Structure1189

/-!
# A membership test directly on the prime exponents

Only exponents above the default height consume an exception. Supplying
exactly those exceptions yields a number divisible by the given modulus.
-/
namespace E1189.Grouped
open Finset Envelope Direct

def admissibleWith (n r d : ℕ) : Prop :=
  1 < d ∧ (∀ p, d.factorization p ≠ 0 →
    p ∈ Envelope.primes (n+1) ∧ d.factorization p ≤ n+1) ∧
  ((Envelope.primes (n+1)).filter fun p =>
    Direct.readEntry n p [] < d.factorization p).card ≤ r

def admissibleExponent (n d : ℕ) : Prop := admissibleWith n (Direct.budget n) d

theorem admissibleWith_iff (n r d : ℕ) :
    admissibleWith n r d ↔
    1 < d ∧ (∀ p ∈ d.factorization.support, p ∈ primes (n+1) ∧ d.factorization p ≤ n+1) ∧
    ((primes (n+1)).filter fun p =>
      readEntry n p [] < d.factorization p).card ≤ r := by
  simp only [admissibleWith,Finsupp.mem_support_iff]

instance (n r d : ℕ) : Decidable (admissibleWith n r d) :=
  decidable_of_iff _ (admissibleWith_iff n r d).symm

instance (n d : ℕ) : Decidable (admissibleExponent n d) :=
  inferInstanceAs (Decidable (admissibleWith n (Direct.budget n) d))

private theorem entry_bound {n r : ℕ} {w : List (ℕ × ℕ)} (hw : w ∈ Direct.words (Direct.symbols n) r) (p : ℕ) :
    readEntry n p w ≤ n+1 := by
  simp only [readEntry]
  split
  · exact (card_filter_le _ _).trans_eq (card_range _)
  apply Finset.sup_le
  intro t ht
  have h := (mem_words.mp hw).2 _ (List.mem_toFinset.mp (mem_filter.mp ht).1)
  exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2)

private theorem decode_exp (n p : ℕ) (w : List (ℕ × ℕ)) :
    (Direct.decode n w).factorization p =
      if p ∈ primes (n+1) then readEntry n p w else 0 := by
  have hz (q) (hq : q ∈ primes (n+1)) := pow_ne_zero (readEntry n q w) (prime_mem.mp hq).1.ne_zero
  rw [Direct.decode,Nat.factorization_prod_apply hz]
  have off (q) (hq : q ∈ primes (n+1)) (ne : q ≠ p) :
      (q ^ readEntry n q w).factorization p = 0 := by
    rw [(prime_mem.mp hq).1.factorization_pow,Finsupp.single_apply,if_neg ne]
  split
  · rename_i hp
    rw [sum_eq_single_of_mem p hp off,(prime_mem.mp hp).1.factorization_pow,
      Finsupp.single_apply,if_pos rfl]
  rename_i hp
  exact sum_eq_zero fun q hq => off q hq (fun e => hp (e ▸ hq))

private theorem entry_excess {n p : ℕ} {w : List (ℕ × ℕ)}
    (he : readEntry n p [] < readEntry n p w) : p ∈ w.toFinset.image Prod.fst := by
  by_contra h
  have empty : (w.toFinset.filter fun t => t.1 = p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    exact h (mem_image.mpr ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  simp [readEntry,empty] at he

theorem box_iff_with {n r d : ℕ} :
    d ∈ (((Direct.words (Direct.symbols n) r).biUnion (fun w => (Direct.decode n w).divisors)).filter
      fun d => 1 < d) ↔ admissibleWith n r d := by
  rw [mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨w,hw,hd⟩,hl⟩
    obtain ⟨dv,hz⟩ := Nat.mem_divisors.mp hd
    have bound (p : ℕ) : d.factorization p ≤
        if p ∈ primes (n+1) then readEntry n p w else 0 := by
      rw [← decode_exp]
      exact (Nat.factorization_le_iff_dvd (by omega) hz).mpr dv p
    refine ⟨hl,?_,?_⟩
    · intro p hne
      have h := bound p
      split at h
      · rename_i hp
        exact ⟨hp,h.trans (entry_bound hw p)⟩
      omega
    apply le_trans _ ((card_image_le (s := w.toFinset) (f := Prod.fst)).trans
      (w.toFinset_card_le.trans (mem_words.mp hw).1))
    apply card_le_card
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h := bound p
    rw [if_pos hp] at h
    exact entry_excess (he.trans_le h)
  rintro ⟨hl,allowed,hc⟩
  let excess := (primes (n+1)).filter fun p => readEntry n p [] < d.factorization p
  let w := (excess.image fun p => (p,d.factorization p)).toList
  have included (p) (hp : p ∈ excess) : (p,d.factorization p) ∈ w.toFinset :=
    List.mem_toFinset.mpr (mem_toList.mpr (mem_image_of_mem _ hp))
  have hw : w ∈ Direct.words (Direct.symbols n) r := by
    apply mem_words.mpr
    constructor
    · rw [show w.length = (excess.image fun p => (p,d.factorization p)).card
        from length_toList _]
      exact card_image_le.trans hc
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_toList.mp ht)
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    have le := (allowed p (by omega)).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (prime_mem.mp hp).2),
      mem_range.mpr (Nat.lt_succ_of_le le)⟩
  have hz : Direct.decode n w ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (prime_mem.mp hp).1.ne_zero)
  refine ⟨⟨w,hw,Nat.mem_divisors.mpr ⟨?_,hz⟩⟩,hl⟩
  apply (Nat.factorization_le_iff_dvd (by omega) hz).mp
  intro p
  by_cases zero : d.factorization p = 0
  · rw [zero]; exact Nat.zero_le _
  have hp := (allowed p zero).1
  rw [decode_exp,if_pos hp]
  by_cases he : p ∈ excess
  · have hm : (p,d.factorization p) ∈ w.toFinset.filter (fun t => t.1 = p) :=
      mem_filter.mpr ⟨included p he,rfl⟩
    simp only [readEntry,if_neg (nonempty_iff_ne_empty.mp ⟨_,hm⟩)]
    exact le_sup (f := Prod.snd) hm
  have hd : d.factorization p ≤ readEntry n p [] :=
    le_of_not_gt (fun h => he (mem_filter.mpr ⟨hp,h⟩))
  have empty : (w.toFinset.filter fun t => t.1 = p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,eq⟩ := mem_filter.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_toList.mp (List.mem_toFinset.mp ht))
    exact he ((show q = p from eq) ▸ hq)
  simpa [readEntry,empty] using hd

theorem box_iff {n d : ℕ} :
    d ∈ (((Direct.codes n).biUnion (fun w => (Direct.decode n w).divisors)).filter
      fun d => 1 < d) ↔ admissibleExponent n d :=
  box_iff_with (n := n) (r := Direct.budget n)

#print axioms box_iff_with
#print axioms box_iff
end E1189.Grouped
