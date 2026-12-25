import Exact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-!
# Finite lower bounds for the largest modulus

A prime power p^a occurring in any modulus forces at least p distinct
multiples of p^a in the set. In particular p^(a+1) is at most the cutoff.
The sum of the reciprocals over the k smallest survivors of the cutoff
sieve must be at least one.
-/

namespace E1189
open Finset

theorem power_lcm {p : ℕ} (hp : p.Prime) (e a b : ℕ)
    (hd : p^e ∣ Nat.lcm a b) : p^e ∣ a ∨ p^e ∣ b := by
  induction e generalizing a b with
  | zero => simp
  | succ e ih =>
    by_cases ha : p ∣ a
    · by_cases hb : p ∣ b
      · obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        rw [pow_succ', Nat.lcm_mul_left, Nat.mul_dvd_mul_iff_left hp.pos] at hd
        rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_dvd_mul_iff_left hp.pos]
        exact ih u v hd
      · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hb).pow_left _).dvd_of_dvd_mul_right
          (dvd_trans hd (Nat.lcm_dvd_mul a b)))
    · exact Or.inr (((hp.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_left
        (dvd_trans hd (Nat.lcm_dvd_mul a b)))

theorem power_period {p : ℕ} (hp : p.Prime) (e : ℕ) (ds : List ℕ)
    (avoid : ∀ d ∈ ds, ¬p^(e+1) ∣ d) : ¬p^(e+1) ∣ period ds := by
  induction ds with
  | nil =>
    rw [period]
    intro h
    have le := Nat.le_of_dvd Nat.zero_lt_one h
    have ge : p ≤ p^(e+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ e + 1 by omega)
    have := hp.two_le
    omega
  | cons d ds ih =>
    rw [period]
    intro h
    rcases power_lcm hp (e+1) _ _ h with h | h
    · exact avoid d (by simp) h
    · exact ih (fun a ha => avoid a (by simp [ha])) h

private theorem power_step {p : ℕ} (hp : p.Prime) {e L i j : ℕ}
    (notdiv : ¬p^e ∣ L) (lt : i < j) (small : j < p)
    (eq : i*L % p^e = j*L % p^e) : False := by
  have h := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right L lt.le)).mp eq
  rw [← Nat.sub_mul] at h
  have no : ¬ p ∣ j-i := by
    intro hh
    have := Nat.le_of_dvd (show 0 < j-i by omega) hh
    omega
  exact notdiv (((hp.coprime_iff_not_dvd.mpr no).pow_left e).dvd_of_dvd_mul_left h)

/-- Every p-power used in an irreducible cover has at least p multiples
among its moduli. No assumption that this is the highest power is needed. -/
theorem power_occurrences {S : Finset ℕ} (hs : Irred S) {d p : ℕ}
    (hd : d ∈ S) (hp : p.Prime) (e : ℕ) (dv : p^(e+1) ∣ d) :
    p ≤ (inside S (p^(e+1))).card := by
  by_contra h
  let q := p^(e+1)
  have avoid : ¬q ∣ period (elems (outside S q)) := by
    apply power_period hp e
    exact fun _ hb => (mem_filter.mp (mem_elems.mp hb)).2
  have test : separate q (period (elems (outside S q))) (inside S q).card := by
    intro i hi j hj eq
    have il : i < p := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.lt_of_not_ge h)
    have jl : j < p := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.lt_of_not_ge h)
    rcases lt_trichotomy i j with l | same | g
    · exact (power_step hp avoid l jl eq).elim
    · exact same
    · exact (power_step hp avoid g il eq.symm).elim
  have sub := peel_safe hs (Subset.rfl : S ⊆ S) q
  rw [peel, if_pos test] at sub
  exact (mem_filter.mp (sub hd)).2 dv

theorem multiple_count {S : Finset ℕ} (hv : Valid S) {q x : ℕ}
    (upper : S.sup id ≤ x) : (inside S q).card ≤ x / q := by
  have h : (inside S q).card ≤ (range (x/q)).card := by
    apply card_le_card_of_injOn (fun d => d / q - 1)
    · intro d hd
      obtain ⟨mem, dv⟩ := mem_filter.mp hd
      have le : d ≤ x := Finset.sup_le_iff.mp upper d mem
      have lo := hv d mem
      have nd : 0 < d/q := by
        by_contra h
        have := Nat.div_mul_cancel dv
        rw [Nat.eq_zero_of_not_pos h, zero_mul] at this
        omega
      have := Nat.div_le_div_right (c := q) le
      exact mem_range.mpr (by dsimp; omega)
    · intro a ha b hb eq
      obtain ⟨ma, da⟩ := mem_filter.mp ha
      obtain ⟨mb, db⟩ := mem_filter.mp hb
      have aa := Nat.div_mul_cancel da
      have ab := Nat.div_mul_cancel db
      have pa := hv a ma
      have pb := hv b mb
      have na : a/q ≠ 0 := by
        intro z
        rw [z,zero_mul] at aa
        omega
      have nb : b/q ≠ 0 := by
        intro z
        rw [z,zero_mul] at ab
        omega
      change a/q - 1 = b/q - 1 at eq
      have eqd := congrArg (fun x : ℕ => x + 1) eq
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr na),
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr nb)] at eqd
      rw [eqd, ab] at aa
      exact aa.symm
  rwa [card_range] at h

theorem power_cutoff {S : Finset ℕ} (hs : Irred S) {x d p : ℕ}
    (upper : S.sup id ≤ x) (hd : d ∈ S) (hp : p.Prime)
    (e : ℕ) (dv : p^(e+1) ∣ d) : p^(e+2) ≤ x := by
  have le := (power_occurrences hs hd hp e dv).trans (multiple_count hs.1 upper)
  rw [pow_succ']
  exact (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp le

theorem prime_cutoff {S : Finset ℕ} (hs : Irred S) {x d p : ℕ}
    (upper : S.sup id ≤ x) (hd : d ∈ S) (hp : p.Prime)
    (dv : p ∣ d) : p*p ≤ x := by
  simpa only [zero_add, pow_two] using power_cutoff hs upper hd hp 0 (by simpa using dv)

#print axioms power_cutoff
#print axioms prime_cutoff

/-- One assigned congruence has at most L/d hits in a full period. -/
theorem hits_bound (L d : ℕ) (a : ℤ) (pos : 0 < d) (dv : d ∣ L) :
    ((range L).filter (fun i : ℕ => (i : ℤ) ≡ a [ZMOD (d : ℤ)])).card ≤ L / d := by
  rw [← card_range (L/d)]
  apply card_le_card_of_injOn (fun i => i/d)
  · intro i hi
    have lt := mem_range.mp (mem_filter.mp hi).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rwa [Nat.div_mul_cancel dv]
  · intro i hi j hj eq
    have same := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have residues : i%d = j%d := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, Int.natCast_emod]
      exact same
    have val := Nat.mod_add_div i d
    change i/d = j/d at eq
    rw [residues, eq, Nat.mod_add_div] at val
    exact val.symm

/-- The union bound for the classes of an arbitrary covering assignment. -/
theorem fraction_bound {S : Finset ℕ} (hv : Valid S) (hc : Covers S) :
    (1 : ℚ) ≤ ∑ d ∈ S, 1 / (d : ℚ) := by
  obtain ⟨a, covers⟩ := hc
  let L := period (elems S)
  have pos : 0 < L := period_pos _ (fun d hd => hv d (mem_elems.mp hd))
  let sets := fun d : ℕ => (range L).filter fun i : ℕ => (i : ℤ) ≡ a d [ZMOD (d : ℤ)]
  have sub : range L ⊆ S.biUnion sets := by
    intro i hi
    obtain ⟨d, hd, eq⟩ := covers i
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hi, eq⟩⟩
  have count : L ≤ ∑ d ∈ S, L/d := by
    have h := card_le_card sub
    rw [card_range] at h
    apply le_trans (le_trans h card_biUnion_le)
    apply sum_le_sum
    intro d hd
    exact hits_bound L d (a d) (Nat.lt_trans Nat.zero_lt_one (hv d hd))
      (dvd_period (mem_elems.mpr hd))
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr pos : (0:ℚ) < L)).mp
  rw [mul_one, Finset.mul_sum]
  apply le_trans (Nat.cast_le.mpr count : (L:ℚ) ≤ ↑(∑ d ∈ S, L/d))
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro d hd
  have dp : (0:ℚ) < d := Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one (hv d hd))
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ dp).mpr
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.div_mul_le_self L d)

def smallest (U : Finset ℕ) (k : ℕ) : Finset ℕ :=
  ((U.sort (· ≤ ·)).take k).toFinset

theorem smallest_sub (U : Finset ℕ) (k : ℕ) : smallest U k ⊆ U :=
  fun _ hd => (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hd))

theorem smallest_card {U : Finset ℕ} {k : ℕ} (hl : k ≤ U.card) :
    (smallest U k).card = k := by
  unfold smallest
  have nd : ((U.sort (· ≤ ·)).take k).Nodup :=
    (Finset.sort_nodup U _).sublist (List.take_sublist _ _)
  rw [List.toFinset_card_of_nodup nd, List.length_take, Finset.length_sort, min_eq_left hl]

theorem before {U : Finset ℕ} {k a b : ℕ}
    (ha : a ∈ smallest U k) (hb : b ∈ U) (hbn : b ∉ smallest U k) :
    a ≤ b := by
  let l := U.sort (· ≤ ·)
  have ord : (l.take k ++ l.drop k).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop]
    exact Finset.pairwise_sort _ _
  have rest : b ∈ l.drop k := by
    have h : b ∈ l.take k ++ l.drop k := by
      rw [List.take_append_drop]
      exact (Finset.mem_sort _).mpr hb
    exact (List.mem_append.mp h).resolve_left fun hm => hbn (List.mem_toFinset.mpr hm)
  exact (List.pairwise_append.mp ord).2.2 a (List.mem_toFinset.mp ha) b rest

/-- Among k-element subsets of U, the k smallest elements give the
largest possible reciprocal sum. -/
theorem smallest_max {S U : Finset ℕ} (hv : Valid U) (sub : S ⊆ U) :
    (∑ d ∈ S, (1:ℚ) / d) ≤ ∑ d ∈ smallest U S.card, (1:ℚ) / d := by
  let V := smallest U S.card
  let f := fun d : ℕ => (1:ℚ) / d
  have same : S.card = V.card := (smallest_card (card_le_card sub)).symm
  have gaps := Finset.card_sdiff_comm same
  have compare : (S \ V).sum f ≤ (V \ S).sum f := by
    by_cases has : (S \ V).Nonempty
    · obtain ⟨b, hb, maxb⟩ := exists_max_image _ f has
      have bin := mem_sdiff.mp hb
      have upper := Finset.sum_le_card_nsmul _ _ _ maxb
      rw [gaps] at upper
      apply le_trans upper
      apply Finset.card_nsmul_le_sum
      intro a ha
      have ain := (mem_sdiff.mp ha).1
      have first : a ≤ b := before ain (sub bin.1) bin.2
      have ap : 0 < a := Nat.lt_trans Nat.zero_lt_one
        (hv a (smallest_sub U _ ain))
      exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr ap)
        (Nat.cast_le.mpr first)
    · have se := Finset.not_nonempty_iff_eq_empty.mp has
      rw [se,card_empty] at gaps
      have ve := Finset.card_eq_zero.mp gaps.symm
      rw [se,ve]
  have left := Finset.sum_sdiff (f := f) (inter_subset_left (s₁ := S) (s₂ := V))
  have right := Finset.sum_sdiff (f := f) (inter_subset_right (s₁ := S) (s₂ := V))
  have ldiff : S \ (S ∩ V) = S \ V := by ext d; simp
  have rdiff : V \ (S ∩ V) = V \ S := by ext d; simp
  rw [ldiff] at left
  rw [rdiff] at right
  change S.sum f ≤ V.sum f
  rw [← left, ← right]
  exact add_le_add_left compare _

/-- Combined finite exclusion rule. Both tests are necessary for there
to be an irreducible system of k moduli not exceeding x. -/
theorem density_cutoff {k x : ℕ} (h : ∃ v ∈ Largest k, v ≤ x) :
    k ≤ (pool x).card ∧ (1:ℚ) ≤ ∑ d ∈ smallest (pool x) k, (1:ℚ) / d := by
  obtain ⟨_, ⟨S, hs, rfl, rfl⟩, upper⟩ := h
  have sub := (pool_spec hs).mpr upper
  exact ⟨card_le_card sub,
    le_trans (fraction_bound hs.1 hs.2.1) (smallest_max (pool_valid x) sub)⟩

#print axioms density_cutoff

/-- An adequate prime-power test erases every multiple of q once
there are too few multiples left. -/
theorem prune_power {p x : ℕ} (hp : p.Prime) (e : ℕ) (bad : x < p^(e+2))
    {ds : List ℕ} (trial : p^(e+1) ∈ ds) {U : Finset ℕ} (valid : Valid U)
    (upper : U.sup id ≤ x) {d : ℕ} (keep : d ∈ prune U ds) :
    ¬p^(e+1) ∣ d := by
  induction ds generalizing U with
  | nil => simp at trial
  | cons n ds ih =>
    rw [prune] at keep
    rcases List.mem_cons.mp trial with eq | next
    · subst n
      let q := p^(e+1)
      have count : (inside U q).card < p := by
        apply lt_of_le_of_lt (multiple_count valid upper)
        apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
        rwa [pow_succ'] at bad
      have avoid : ¬q ∣ period (elems (outside U q)) := by
        apply power_period hp e
        exact fun _ hb => (mem_filter.mp (mem_elems.mp hb)).2
      have test : separate q (period (elems (outside U q))) (inside U q).card := by
        intro i hi j hj eq
        have il : i < p := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) count
        have jl : j < p := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) count
        rcases lt_trichotomy i j with l | same | g
        · exact (power_step hp avoid l jl eq).elim
        · exact same
        · exact (power_step hp avoid g il eq.symm).elim
      have out : d ∈ peel U q := prune_sub _ _ keep
      rw [peel, if_pos test] at out
      exact (mem_filter.mp out).2
    · apply ih next (fun d hd => valid d (peel_sub U n hd)) _ keep
      exact Finset.sup_le_iff.mpr fun d hd => Finset.sup_le_iff.mp upper d (peel_sub U n hd)

/-- The same prime-power cutoff holds for every surviving candidate,
even before testing coverability. -/
theorem pool_power_cutoff {x d p : ℕ} (hd : d ∈ pool x) (hp : p.Prime)
    (e : ℕ) (dv : p^(e+1) ∣ d) : p^(e+2) ≤ x := by
  let U := (range (x+1)).filter (fun n => 1 < n)
  have valid : Valid U := fun _ h => (mem_filter.mp h).2
  have upper : U.sup id ≤ x := Finset.sup_le_iff.mpr fun _ h =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have dm : d ∈ U := prune_sub U (elems U).reverse hd
  have dp := valid d dm
  have lo : 1 < p^(e+1) := by
    have ge : p ≤ p^(e+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ e + 1 by omega)
    exact lt_of_lt_of_le hp.one_lt ge
  have hi : p^(e+1) ≤ x :=
    le_trans (Nat.le_of_dvd (by omega) dv) (Finset.sup_le_iff.mp upper d dm)
  have trial : p^(e+1) ∈ (elems U).reverse :=
    List.mem_reverse.mpr (mem_elems.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega),lo⟩))
  exact Nat.le_of_not_lt fun bad => prune_power hp e bad trial valid upper hd dv

def largePrimes (x : ℕ) := (range (x+1)).filter (fun p => p.Prime ∧ x < p*p)
def multiplesTo (x p : ℕ) := (range (x/p)).image (fun i => (i+1)*p)

theorem multiple_info {x p d : ℕ} (hp : p.Prime) (hd : d ∈ multiplesTo x p) :
    1 < d ∧ d ≤ x ∧ p ∣ d := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
  have le := Nat.mul_le_mul_right p (show i+1 ≤ x/p from mem_range.mp hi)
  have lb := Nat.mul_le_mul_right p (show 1 ≤ i+1 by omega)
  rw [one_mul] at lb
  exact ⟨lt_of_lt_of_le hp.one_lt lb, le_trans le (Nat.div_mul_le_self x p), dvd_mul_left _ _⟩

theorem multiple_size (x : ℕ) {p : ℕ} (hp : p.Prime) :
    (multiplesTo x p).card = x / p := by
  unfold multiplesTo
  rw [card_image_of_injective, card_range]
  intro a b eq
  exact Nat.succ.inj (Nat.mul_right_cancel hp.pos eq)

theorem multiple_disjoint (x : ℕ) :
    (↑(largePrimes x) : Set ℕ).PairwiseDisjoint (multiplesTo x) := by
  intro p hp q hq ne
  obtain ⟨prime, big⟩ := (mem_filter.mp hp).2
  obtain ⟨prime', big'⟩ := (mem_filter.mp hq).2
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨pos, hi, div⟩ := multiple_info prime hd
  have div' := (multiple_info prime' hd').2.2
  have prod := ((Nat.coprime_primes prime prime').mpr ne).mul_dvd_of_dvd_of_dvd div div'
  have small : p*q ≤ x := (Nat.le_of_dvd (by omega) prod).trans hi
  rcases le_total p q with hpq | hqp
  · exact (not_le_of_gt big) ((Nat.mul_le_mul_left p hpq).trans small)
  · exact (not_le_of_gt big') ((Nat.mul_le_mul_right q hqp).trans small)

/-- Exact finite smoothness bound. The sieve can delete more numbers
than this formula alone accounts for. -/
theorem pool_size_bound {x : ℕ} (pos : 0 < x) :
    (pool x).card + 1 + (∑ p ∈ largePrimes x, x/p) ≤ x := by
  let A := (largePrimes x).biUnion (multiplesTo x)
  have size : A.card = ∑ p ∈ largePrimes x, x/p := by
    unfold A
    rw [Finset.card_biUnion (multiple_disjoint x)]
    exact sum_congr rfl fun p hp => multiple_size x (mem_filter.mp hp).2.1
  have apart : Disjoint (pool x) A := by
    apply Finset.disjoint_left.mpr
    intro d hd ha
    obtain ⟨p, hp, pd⟩ := mem_biUnion.mp ha
    obtain ⟨prime, big⟩ := (mem_filter.mp hp).2
    have bound := pool_power_cutoff hd prime 0 (by simpa using (multiple_info prime pd).2.2)
    rw [zero_add, pow_two] at bound
    exact (not_le_of_gt big) bound
  have members : ∀ d ∈ pool x ∪ A, 1 < d ∧ d ≤ x := by
    intro d hd
    rcases mem_union.mp hd with hs | ha
    · have mem := mem_filter.mp (prune_sub _ _ hs)
      exact ⟨mem.2, Nat.le_of_lt_succ (mem_range.mp mem.1)⟩
    · obtain ⟨p, hp, pd⟩ := mem_biUnion.mp ha
      have info := multiple_info (mem_filter.mp hp).2.1 pd
      exact ⟨info.1,info.2.1⟩
  have n0 : 0 ∉ pool x ∪ A := fun h => (by have := members 0 h; omega)
  have n1 : 1 ∉ insert 0 (pool x ∪ A) := by
    intro h
    rcases mem_insert.mp h with eq | hd
    · omega
    · exact lt_irrefl _ (members _ hd).1
  have sub : insert 1 (insert 0 (pool x ∪ A)) ⊆ range (x+1) := by
    intro d hd
    apply mem_range.mpr
    simp only [mem_insert] at hd
    rcases hd with eq | eq | hm
    · omega
    · omega
    · exact Nat.lt_succ_of_le (members _ hm).2
  have cnt := card_le_card sub
  rw [card_insert_of_notMem n1, card_insert_of_notMem n0, card_union_of_disjoint apart,
    size, card_range] at cnt
  omega

theorem minimum_density {k : ℕ} (hk : 5 ≤ k) :
    let x := leastModulus k
    k + 1 + (∑ p ∈ largePrimes x, x/p) ≤ x ∧
      (1:ℚ) ≤ ∑ d ∈ smallest (pool x) k, (1:ℚ) / d := by
  let x := leastModulus k
  have hx : x ∈ Largest k := (exact_minimum k hk).1
  have lo := size_lower hx
  obtain ⟨cnt, frac⟩ := density_cutoff ⟨x, hx, le_rfl⟩
  have bound := pool_size_bound (x := x) (by omega)
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right cnt 1) _) bound, frac⟩

#print axioms pool_power_cutoff
#print axioms pool_size_bound
#print axioms minimum_density
end E1189
