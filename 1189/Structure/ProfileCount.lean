import ProfileInteger

/-! The number of possible lcm profiles after the restriction is also
small. Only primes at which the profile disagrees need to be recorded.
There can be at most t exceptional primes larger than t+1 if the total
weighted disagreement is at most t^2. -/

namespace E1189.Envelope
open Finset Real
set_option maxHeartbeats 2000000

private def words (B : Finset (ℕ × ℕ)) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | m+1 => insert [] (B.biUnion fun t => (words B m).image (List.cons t))

private theorem mem_words {xs : List (ℕ × ℕ)} {B : Finset (ℕ × ℕ)} {m : ℕ} :
    xs ∈ words B m ↔ xs.length ≤ m ∧ ∀ t ∈ xs, t ∈ B := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ m ih =>
    cases xs with
    | nil => simp [words]
    | cons t xs =>
      simp [words, ih]
      tauto

private theorem words_card (B : Finset (ℕ × ℕ)) (m : ℕ) :
    (words B m).card ≤ (B.card+1)^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    apply (card_insert_le _ _).trans
    calc
      _ ≤ (∑ _t ∈ B, (words B m).card) + 1 := Nat.add_le_add_right
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _
      _ = B.card * (words B m).card + 1 := by simp
      _ ≤ B.card * (B.card+1)^m + (B.card+1)^m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))
      _ = _ := by rw [pow_succ', add_mul,one_mul]

open scoped Classical
noncomputable section

private def differs (n N p : ℕ) : Prop :=
  ∃ j ∈ range (n+1), ¬ (j < N.factorization p ↔ selected (n+1) n p j = true)

def changes (n N : ℕ) := (primes (n+1)).filter (differs n N)

theorem changes_expense (n N : ℕ) :
    ∑ p ∈ changes n N, (p-1) ≤ digitDistance (n+1) n N.factorization := by
  let f (p j : ℕ) :=
    if (j < N.factorization p ↔ selected (n+1) n p j = true) then 0 else p-1
  have sub : changes n N ⊆ primes (n+1) := filter_subset _ _
  unfold digitDistance
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro p hp
  obtain ⟨j,hj,h⟩ := (mem_filter.mp hp).2
  have c := single_le_sum (f:=f p) (fun _ _ => Nat.zero_le _) hj
  rw [show f p j = p-1 by unfold f; rw [if_neg h]] at c
  exact c

theorem changes_card (n N t : ℕ)
    (hd : digitDistance (n+1) n N.factorization ≤ t^2) :
    (changes n N).card ≤ 2*t := by
  let S := changes n N
  let A := S.filter (fun p => t < p-1)
  let B := S.filter (fun p => ¬ t < p-1)
  have a : A.card ≤ t := by
    have e : ∑ _ ∈ A, (t+1) ≤ ∑ p ∈ A, (p-1) :=
      sum_le_sum fun _ hp => (mem_filter.mp hp).2
    rw [sum_const,smul_eq_mul] at e
    have z := e.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
      ((changes_expense n N).trans hd))
    by_contra! lt
    have l := (Nat.mul_le_mul_right (t+1) lt).trans z
    nlinarith
  have b : B.card ≤ t := by
    have incl : B ⊆ Icc 2 (t+1) := by
      intro p hp
      obtain ⟨hp,ht⟩ := mem_filter.mp hp
      have pp := (prime_mem.mp (mem_filter.mp hp).1).1.two_le
      exact mem_Icc.mpr (by omega)
    have le := card_le_card incl
    rw [Nat.card_Icc] at le
    omega
  have e : A.card + B.card = S.card := card_filter_add_card_filter_not _
  change S.card ≤ _
  omega

def Candidate (n N : ℕ) : Prop :=
  N ≠ 0 ∧ (∀ p, N.factorization p ≠ 0 → p ∈ primes (n+1) ∧
    N.factorization p ≤ n+1) ∧ retain n N = true

theorem lcm_candidate {n : ℕ} {S : Finset ℕ} (hs : S ∈ retained n) :
    Candidate n (S.lcm id) := by
  obtain ⟨h,ret⟩ := mem_filter.mp hs
  obtain ⟨irr,eq,_⟩ := familyAt_spec.mp h
  have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr fun _ hd =>
    (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
  refine ⟨nz,?_,ret⟩
  intro p hp
  have f : p ∈ (S.lcm id).primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hp
  have pr := Nat.prime_of_mem_primeFactors f
  have pos := Nat.pos_of_ne_zero hp
  have l := Short.bounds irr (lcm_present irr.1 pr pos)
  subst n
  have u := prime_mem.mpr ⟨pr,l.1⟩
  exact ⟨u,lcm_bounded irr _ u⟩

private def record (n N : ℕ) :=
  ((changes n N).image fun p => (p,N.factorization p)).toList

private theorem record_value {n N M p : ℕ} (eq : record n N = record n M)
    (hp : p ∈ changes n N) : N.factorization p = M.factorization p := by
  have h : (p,N.factorization p) ∈ record n N :=
    mem_toList.mpr (mem_image.mpr ⟨p,hp,rfl⟩)
  rw [eq] at h
  obtain ⟨q,_,he⟩ := mem_image.mp (mem_toList.mp h)
  obtain ⟨rfl,hv⟩ := Prod.mk.inj he
  exact hv.symm

private theorem record_dvd {n N M : ℕ} (hN : Candidate n N) (hM : Candidate n M)
    (eq : record n N = record n M) : N ∣ M := by
  apply (Nat.factorization_le_iff_dvd hN.1 hM.1).mp
  intro p
  by_contra! lt
  have hp := hN.2.1 p (Nat.ne_zero_of_lt lt)
  have hj := mem_range.mpr (lt.trans_le hp.2)
  by_cases c : selected (n+1) n p (M.factorization p) = true
  · have u : p ∈ changes n M := mem_filter.mpr
      ⟨hp.1,_,hj,fun he => (lt_irrefl _) (he.mpr c)⟩
    exact lt.ne (record_value eq.symm u)
  · have u : p ∈ changes n N := mem_filter.mpr ⟨hp.1,_,hj,fun he => c (he.mp lt)⟩
    exact lt.ne' (record_value eq u)

theorem candidates_bound {n t : ℕ} (hn : 1 ≤ n) (ht : roundedRadius n ≤ (t:ℝ)^2)
    (A : Finset ℕ) (h : ∀ N ∈ A, Candidate n N) :
    A.card ≤ ((n+2)^2 + 1)^(2*t) := by
  let B := range (n+2) ×ˢ range (n+2)
  have g : Set.InjOn (record n) A := by
    intro N hN M hM eq
    exact Nat.dvd_antisymm (record_dvd (h _ hN) (h _ hM) eq)
      (record_dvd (h _ hM) (h _ hN) eq.symm)
  have sub : A.image (record n) ⊆ words B (2*t) := by
    intro xs hx
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hx
    have d := ((retain_spec hn N).mp (h _ hN).2.2).trans ht
    rw [← digitDistance_spec (show 2 ≤ n+1 by omega)] at d
    have c := changes_card n N t (by exact_mod_cast d)
    apply mem_words.mpr
    constructor
    · rw [record,length_toList]
      exact card_image_le.trans c
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_toList.mp hq)
    have l := (prime_mem.mp (mem_filter.mp hp).1).2
    have b : N.factorization p ≤ n+1 := by
      by_cases hz : N.factorization p = 0
      · omega
      exact ((h _ hN).2.1 p hz).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),
      mem_range.mpr (Nat.lt_succ_of_le b)⟩
  rw [← card_image_of_injOn g]
  refine (card_le_card sub).trans ?_
  have c := words_card B (2*t)
  simpa [B,sq] using c

theorem profile_count {n : ℕ} (hn : 1 ≤ n) :
    ((retained n).image fun S => S.lcm id).card ≤
      ((n+2)^2 + 1)^(2 * ⌈√(roundedRadius n)⌉₊) := by
  have a := Nat.le_ceil (√(roundedRadius n))
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  rw [Real.sq_sqrt (by unfold roundedRadius root8; positivity)] at b
  apply candidates_bound hn b
  intro N hN
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hN
  exact lcm_candidate hs

#print axioms candidates_bound
#print axioms profile_count
end
end E1189.Envelope
