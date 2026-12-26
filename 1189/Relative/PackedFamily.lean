import Structure1189

/-! # A product of independent rows, before taking distinct images

A word of prime-power positions determines a finite set of options in
each row. Choose one modulus in each row independently. Repetitions,
permutations and distinct words encoding the same set are all charged
to the upper bound. No covering or irreducibility test occurs in the
definition of the product.
-/
namespace E1189.PackedFamily
open Short Expanded Finset
open private words box mem_words card_words row card_row best best_legal subset_best
  packed_exp from ShortCode ShortReal
set_option maxHeartbeats 2000000

/-- All words of length at most n on prime-power positions (p,a)
with p prime, p ≤ n+1 and a ≤ n+1. -/
def schedules (n : ℕ) : Finset (List Ax) := words (box n) n

/-- The longest affordable prefix, as a set. Repeated positions are free. -/
def prefixSet (xs : List Ax) (r : ℕ) : Finset Ax := best xs r

def positions (d : ℕ) : Finset Ax :=
  d.primeFactors.biUnion fun p => (range (d.factorization p)).image fun a => (p,a)

theorem mem_positions {d : ℕ} (hd : d ≠ 0) (t : Ax) :
    t ∈ positions d ↔ t.1.Prime ∧ radius t ∣ d := by
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have hpr := (Nat.mem_primeFactors.mp hp).1
    exact ⟨hpr,(hpr.pow_dvd_iff_le_factorization hd).mpr (mem_range.mp ha)⟩
  rintro ⟨hp,h⟩
  have pd : t.1 ∣ d := dvd_trans (dvd_pow_self t.1 (by omega : t.2 + 1 ≠ 0)) h
  exact mem_biUnion.mpr ⟨t.1,Nat.mem_primeFactors.mpr ⟨hp,pd,hd⟩,
    mem_image.mpr ⟨t.2,mem_range.mpr ((hp.pow_dvd_iff_le_factorization hd).mp h),rfl⟩⟩

/-- A row uses only the positions in the schedule, and at most
floor(log₂ n) positions outside the prefix of budget i+1. -/
def choices (n : ℕ) (xs : List Ax) (i : Fin n) :=
  (range (maxValue n+1)).filter fun d =>
    1 < d ∧ positions d ⊆ xs.toFinset ∧
      (positions d \ prefixSet xs (i.val+1)).card ≤ Nat.log 2 n

def raw (n : ℕ) : Finset (List Ax × (Fin n → ℕ)) :=
  (schedules n).biUnion fun xs =>
    (Fintype.piFinset (choices n xs)).image fun s => (xs,s)

def decode {n : ℕ} (c : List Ax × (Fin n → ℕ)) : Finset ℕ := univ.image c.2

theorem mem_raw {n : ℕ} {c : List Ax × (Fin n → ℕ)} :
    c ∈ raw n ↔ c.1 ∈ schedules n ∧ ∀ i, c.2 i ∈ choices n c.1 i := by
  constructor
  · intro hc
    obtain ⟨xs,hx,h⟩ := mem_biUnion.mp hc
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨hx,Fintype.mem_piFinset.mp hs⟩
  rintro ⟨hx,hs⟩
  exact mem_biUnion.mpr ⟨c.1,hx,mem_image.mpr ⟨c.2,Fintype.mem_piFinset.mpr hs,rfl⟩⟩

theorem valid {n : ℕ} {c : List Ax × (Fin n → ℕ)} (hc : c ∈ raw n) :
    Valid (decode c) := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp ((mem_raw.mp hc).2 i)).2.1

theorem maximum {n : ℕ} {c : List Ax × (Fin n → ℕ)} (hc : c ∈ raw n) :
    ∀ d ∈ decode c, d ≤ maxValue n := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((mem_raw.mp hc).2 i)).1)

theorem mem {n : ℕ} {S : Finset ℕ} (h : Irred S) (e : S.card = n) :
    ∃ c ∈ raw n, decode c = S := by
  subst n
  obtain ⟨xs,hl,hall,s,hs,hrow⟩ :=
    Short.packed h (Nat.log 2 S.card) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  refine ⟨(xs,s),mem_raw.mpr ⟨mem_words.mpr ⟨hl,?_⟩,?_⟩,hs⟩
  · intro t ht
    obtain ⟨hp,ha,hb⟩ := hall t ht
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),hp⟩,
      mem_range.mpr (Nat.lt_succ_of_le hb)⟩
  intro i
  obtain ⟨hd,hunder,r,hr,hshort⟩ := hrow i
  have hsub : positions (s i) ⊆ xs.toFinset := by
    intro t ht
    obtain ⟨hp,hv⟩ := (mem_positions hd.ne' t).mp ht
    exact List.mem_toFinset.mpr (hunder t hp hv)
  have hi : s i ∈ S := hs ▸ mem_image_of_mem _ (mem_univ i)
  have hle : s i ≤ maxValue S.card :=
    (le_sup (f := id) hi).trans (universal_bound _ S h rfl)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),h.1 _ hi,hsub,
    (card_le_card ?_).trans hshort⟩
  intro t ht
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub ht,fun hm => hn (subset_best hr hm)⟩,
    ((mem_positions hd.ne' t).mp ht).2⟩

theorem choices_bound {n : ℕ} {xs : List Ax} (hx : xs ∈ schedules n) (j : Fin n) :
    (choices n xs j).card ≤ (n+2)^(3*Nat.log 2 n) * budgetMax n (j.val+1) := by
  classical
  apply le_trans _ (card_row (range (maxValue n+1)) (best_legal hx))
  apply card_le_card
  intro d hd
  obtain ⟨hd,hpos,hsub,hshort⟩ := mem_filter.mp hd
  have pos := Nat.zero_lt_one.trans hpos
  refine mem_filter.mpr ⟨hd,pos,?_,(card_le_card ?_).trans hshort⟩
  · intro t hp hv
    exact (mem_words.mp hx).2 t (List.mem_toFinset.mp (hsub
      ((mem_positions pos.ne' t).mpr ⟨hp,hv⟩)))
  intro t ht
  obtain ⟨ht,hv⟩ := mem_filter.mp ht
  obtain ⟨hb,hn⟩ := mem_sdiff.mp ht
  have hp : t.1.Prime := (mem_filter.mp (mem_product.mp hb).1).2
  exact mem_sdiff.mpr ⟨(mem_positions pos.ne' t).mpr ⟨hp,hv⟩,hn⟩

theorem count_bound (n : ℕ) :
    (raw n).card ≤ (n+2)^(3*n+3*n*Nat.log 2 n) * ∏ j : Fin n, budgetMax n (j.val+1) := by
  let T := ∏ j : Fin n, (n+2)^(3*Nat.log 2 n) * budgetMax n (j.val+1)
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _xs ∈ schedules n, T)
  · apply sum_le_sum
    intro xs hx
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    exact prod_le_prod' fun j _ => choices_bound hx j
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right T (card_words n n)).trans
  unfold T
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,←mul_assoc,←pow_mul,←pow_add]
  exact le_of_eq (by ring)

open Real

/-- Even before removing repetitions, the total product has the predicted
leading entropy, with a fully explicit upper bound. -/
theorem bound {n : ℕ} (hn : 10 ≤ n) :
    ((raw n).card : ℝ) ≤ (Results.I n : ℝ) * Real.exp (53 * n * (Real.log n)^2) := by
  rw [Results.original]
  have pos : 0 < (numberOfSets n:ℝ) := Nat.cast_pos.mpr (Short.total_pos (by omega))
  apply (packed_exp (count_bound n) (fun j => budgetMax_bound n (j.val+1))).trans
  rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => Envelope.value (n+1) (i+1)),
    ← Real.exp_log pos, ← Real.exp_add, Real.exp_le_exp]
  have ⟨l,u,b⟩ := Scale.logs hn
  have p := Nat.cast_nonneg (α:=ℝ) n
  have x : 3*(n:ℝ)+3*n*(Nat.log 2 n) ≤ 9*n*log n := by
    nlinarith only [mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left b p]
  have s : 0 ≤ log n := by linarith
  have z := mul_le_mul x u (Real.log_nonneg (by linarith)) (by positivity)
  have v : Envelope.error (n+1) 2 ≤ 7*(log n)^2 := by
    unfold Envelope.error
    norm_num [add_assoc]
    nlinarith
  have low := Scale.lower hn
  unfold Scale.area at low
  have sq : log n ≤ (log n)^2 := by nlinarith
  linarith only [low,z,mul_le_mul_of_nonneg_left v p,mul_le_mul_of_nonneg_left sq p]

#print axioms mem
#print axioms valid
#print axioms bound
end E1189.PackedFamily
