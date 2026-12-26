import Triad
import Early

/-! Recover spare funds from the first terms. All positions are zero-based,
and block endpoints are inclusive. The earlier finite price inequalities
and the original funding argument with unused slots retained are hypotheses. -/
open Finset
open scoped Classical
noncomputable section
namespace Triad357.Suffix
open Triad357.Early
set_option maxHeartbeats 1300000

def psum (a : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, a i
def block (a : ℕ → ℕ) (i j : ℕ) : ℕ := psum a (j+1) - psum a i

def Valid (a : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i j p q, i ≤ j → j < k → p ≤ q → q < k →
    block a i j = block a p q → i = p ∧ j = q

def available (a : ℕ → ℕ) (n k u d : ℕ) : Prop :=
  3*n < 5*d ∧ ∀ j ∈ Ico u k, ∀ i ∈ range (j+1), block a i j ≠ d

/-- All slots in (3n/5,n] except sums ending at or after position u. -/
def spare (a : ℕ → ℕ) (n k u : ℕ) : Finset ℕ :=
  (range (n+1)).filter (available a n k u)

def small (a : ℕ → ℕ) (n u : ℕ) : Finset ℕ :=
  (range u).filter fun j => 5*psum a (j+1) ≤ 3*n

theorem psum_mono (a : ℕ → ℕ) : Monotone (psum a) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

theorem small_total (a : ℕ → ℕ) (n u : ℕ) :
    5*(∑ i ∈ small a n u, a i) ≤ 3*n := by
  let S := small a n u
  change 5*(∑ i ∈ S, a i) ≤ 3*n
  by_cases h : S.Nonempty
  · have incl : S ⊆ range (S.max' h + 1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
    have le : (∑ i ∈ S, a i) ≤ psum a (S.max' h+1) := sum_le_sum_of_subset incl
    exact (Nat.mul_le_mul_left 5 le).trans (mem_filter.mp (max'_mem S h)).2
  · simp [not_nonempty_iff_eq_empty.mp h]

variable {a : ℕ → ℕ} {n k u : ℕ}

theorem spare_mem (valid : Valid a k) (cut : u ≤ k) (total : psum a u ≤ n)
    {i j : ℕ} (hij : i ≤ j) (hj : j < u) (big : 3*n < 5*block a i j) :
    block a i j ∈ spare a n k u := by
  have le : psum a (j+1) ≤ n := (psum_mono a (by omega : j+1 ≤ u)).trans total
  refine mem_filter.mpr ⟨mem_range.mpr ?_, big, ?_⟩
  · unfold block
    omega
  · intro q hq p hp eq
    obtain ⟨lq, rq⟩ := mem_Ico.mp hq
    have pq := mem_range.mp hp
    have := (valid p q i j (by omega) rq hij (by omega) eq).2
    omega

/-- For every early endpoint past the cutoff take the full prefix.
Except at the first such endpoint, also take the suffix omitting term zero. -/
theorem payments (inc : StrictMono a) (valid : Valid a k)
    (cut : u ≤ k) (total : psum a u ≤ n) :
    2*u ≤ 2*(small a n u).card + (spare a n k u).card + 1 := by
  let B := (range u).filter fun j => ¬ 5*psum a (j+1) ≤ 3*n
  have split : (small a n u).card + B.card = u := by
    unfold small
    dsimp only [B]
    rw [card_filter_add_card_filter_not, card_range]
  by_cases ne : B.Nonempty
  · let b := B.min' ne
    let C := B.erase b
    have bc : b ∈ B := B.min'_mem ne
    have count_c : C.card + 1 = B.card := card_erase_add_one bc
    have indexes {j : ℕ} (hj : j ∈ B) : j < u ∧ 3*n < 5*psum a (j+1) := by
      obtain ⟨l,r⟩ := mem_filter.mp hj
      exact ⟨mem_range.mp l, lt_of_not_ge r⟩
    have later {j : ℕ} (hj : j ∈ C) : b < j ∧ j < u := by
      obtain ⟨neq, mem⟩ := mem_erase.mp hj
      exact ⟨lt_of_le_of_ne (B.min'_le _ mem) (Ne.symm neq), (indexes mem).1⟩
    have first : B.image (block a 0) ⊆ spare a n k u := by
      apply image_subset_iff.mpr
      intro j hj
      apply spare_mem valid cut total (Nat.zero_le _) (indexes hj).1
      simpa [block, psum] using (indexes hj).2
    have second : C.image (block a 1) ⊆ spare a n k u := by
      apply image_subset_iff.mpr
      intro j hj
      obtain ⟨bj, ju⟩ := later hj
      apply spare_mem valid cut total (by omega) ju
      have h := (indexes bc).2
      have le := psum_mono a (by omega : b+1 ≤ j)
      have start : a 0 ≤ a j := inc.monotone (Nat.zero_le _)
      have at_one : psum a 1 = a 0 := by simp [psum]
      have at_next : psum a (j+1) = psum a j + a j := sum_range_succ _ _
      rw [block, at_one, at_next]
      omega
    have inj₀ : Set.InjOn (block a 0) ↑B := by
      intro i hi j hj eq
      exact (valid 0 i 0 j (Nat.zero_le _) (lt_of_lt_of_le (indexes hi).1 cut)
        (Nat.zero_le _) (lt_of_lt_of_le (indexes hj).1 cut) eq).2
    have inj₁ : Set.InjOn (block a 1) ↑C := by
      intro i hi j hj eq
      obtain ⟨bi, iu⟩ := later hi
      obtain ⟨bj, ju⟩ := later hj
      exact (valid 1 i 1 j (by omega) (by omega) (by omega) (by omega) eq).2
    have separate : Disjoint (B.image (block a 0)) (C.image (block a 1)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,ei⟩ := mem_image.mp hx
      obtain ⟨j,hj,ej⟩ := mem_image.mp hy
      obtain ⟨bj,ju⟩ := later hj
      have iu := (indexes hi).1
      have z := (valid 0 i 1 j (by omega) (by omega) (by omega) (by omega)
        (ei.trans ej.symm)).1
      omega
    have card := card_le_card (union_subset first second)
    rw [card_union_of_disjoint separate, card_image_iff.mpr inj₀, card_image_iff.mpr inj₁] at card
    omega
  · have zero : B.card = 0 := by simp [not_nonempty_iff_eq_empty.mp ne]
    omega

/-- Only the original funding data. Any mark above 3n/5 and every
previously used sum have a representation ending after the early terms. -/
def Later (a : ℕ → ℕ) (u k d : ℕ) : Prop :=
  ∃ i j, i ≤ j ∧ u ≤ j ∧ j < k ∧ block a i j = d

structure Original (a : ℕ → ℕ) (n k u P : ℕ) where
  V : Finset ℕ
  D : Finset ℕ
  price : ℕ → ℕ
  s : ℕ
  mark : ∀ d, 3*n < 5*d → d ≤ n → d ∉ V → Later a u k d
  inside : D ⊆ V
  late : ∀ d ∈ D, Later a u k d
  cap : ∀ d ∈ V, price d ≤ 12
  high : ∀ d ∈ V, 3*n < 5*d → price d = 6
  total_price : (∑ d ∈ V, price d) = P
  slots : 12*V.card + 12*k ≤ 6*n + 12*s + 18
  used : 12*s + (∑ d ∈ D, price d) ≤ 12*D.card + 12*u + 54

theorem recover {P : ℕ} (old : Original a n k u P) :
    12*k + P + 6*(spare a n k u).card ≤ 6*n + 12*u + 72 := by
  let W := spare a n k u
  have props {d : ℕ} (hd : d ∈ W) : 3*n < 5*d ∧ d ≤ n ∧ ¬ Later a u k d := by
    obtain ⟨lo, hi, unused⟩ := mem_filter.mp hd
    refine ⟨hi, Nat.le_of_lt_succ (mem_range.mp lo), ?_⟩
    rintro ⟨i,j,ij,uj,jk,eq⟩
    exact unused j (mem_Ico.mpr ⟨uj,jk⟩) i (mem_range.mpr (Nat.lt_succ_of_le ij)) eq
  have inV : W ⊆ old.V := by
    intro d hd
    obtain ⟨hi, lo, never⟩ := props hd
    by_contra out
    exact never (old.mark d hi lo out)
  have sep : Disjoint old.D W := disjoint_left.mpr fun _ hd hw =>
    (props hw).2.2 (old.late _ hd)
  have value : (∑ d ∈ W, old.price d) = W.card * 6 := by
    calc
      _ = ∑ _d ∈ W, (6:ℕ) := sum_congr rfl fun d hd => old.high d (inV hd) (props hd).1
      _ = _ := by rw [sum_const, smul_eq_mul]
  have inc := union_subset old.inside inV
  have ctotal := card_sdiff_add_card_eq_card inc
  have ptotal := sum_sdiff (f := old.price) inc
  rw [card_union_of_disjoint sep] at ctotal
  rw [sum_union sep, value, old.total_price] at ptotal
  have cap := sum_le_card_nsmul (old.V \ (old.D ∪ W)) old.price 12
    (fun d hd => old.cap d (mem_sdiff.mp hd).1)
  rw [smul_eq_mul] at cap
  change (∑ x ∈ old.V \ (old.D ∪ W), old.price x) ≤ (old.V \ (old.D ∪ W)).card*12 at cap
  have hh := old.slots
  have hv := old.used
  change 12*k + P + 6*W.card ≤ _
  omega

/-- The four price estimates at an arbitrary threshold, with the earlier
funding inequality retaining six units for each unused high slot. -/
structure Ledger (A : Finset ℕ) (p : ℕ) where
  terms : ℕ → ℕ
  inc : StrictMono terms
  inside : ∀ i < count A p, terms i ∈ A
  valid : Valid terms (count A p)
  u : ℕ
  cut : u ≤ count A p
  total : psum terms u ≤ p
  PF : ℕ
  PB : ℕ
  PW : ℕ
  H : ℕ
  R : ℕ
  original : Original terms p (count A p) u (PF + PW + 6*R)
  f : 11 * (9*p/5 - 3*p/2) ≤ 15*PF + 1324
  b : 11 * (9*p/5 - 27*p/16) ≤ 15*PB + 1324
  w : 11 * (2*p - 9*p/5) ≤ 20*PW + 1320
  vacancies : 12*H + PB ≤ PF + 6
  triad : p ≤ 16*(4*H + 6*R + 27)

def Scan (A : Finset ℕ) : Prop := ∀ p : ℕ, 0 < p → Nonempty (Ledger A p)

variable {A : Finset ℕ}

theorem reduced (L : Ledger A n) :
    ∃ S : Finset ℕ, S ⊆ A ∧ 5*(∑ a ∈ S, a) ≤ 3*n ∧
      450*count A n ≤ 212*n + 450*S.card + 9825 := by
  let J := small L.terms n L.u
  refine ⟨J.image L.terms, ?_, ?_, ?_⟩
  · refine image_subset_iff.mpr ?_
    intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    exact L.inside i (lt_of_lt_of_le h L.cut)
  · rw [sum_image L.inc.injective.injOn]
    exact small_total L.terms n L.u
  · rw [card_image_of_injective _ L.inc.injective]
    obtain ⟨ff, bb, ww⟩ := Triad357.price_bounds L.f L.b L.w
    have h0 := recover L.original
    have h1 := L.vacancies
    have h2 := L.triad
    have pay : 2*L.u ≤ 2*J.card + (spare L.terms n (count A n) L.u).card + 1 :=
      payments L.inc L.valid L.cut L.total
    omega

def q : ℝ := 3/5
def U (x : ℝ) : ℝ := T (q*x)
theorem q_pos : 0 < q := by unfold q; norm_num

theorem reduced_real (L : Ledger A n) :
    ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, (a:ℝ)) ≤ q*n ∧
      (count A n : ℝ) ≤ c*n + S.card + 131/6 := by
  obtain ⟨S, sub, total, bound⟩ := reduced L
  refine ⟨S, sub, ?_, ?_⟩
  · have h : 5*(∑ a ∈ S, (a:ℝ)) ≤ 3*n := by
      rw [← Nat.cast_sum]
      exact_mod_cast total
    unfold q
    linarith only [h]
  · have h : 450*(count A n : ℝ) ≤ 212*n + 450*S.card + 9825 := by
      exact_mod_cast bound
    unfold c
    linarith only [h]

private theorem zero_count (pos : ∀ a ∈ A, 0 < a) : count A 0 = 0 := by
  unfold count
  rw [filter_eq_empty_iff.mpr (fun a ha => not_le.mpr (pos a ha)), card_empty]

theorem basic (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (p : ℕ) :
    (count A p : ℝ) ≤ c*p + √(2*q*p) + 43/2 := by
  by_cases hp : 0 < p
  · obtain ⟨L⟩ := scan p hp
    obtain ⟨S, sub, total, claim⟩ := reduced_real L
    have tri : (S.card : ℝ)*(S.card+1) ≤ 2*(∑ a ∈ S, (a : ℝ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast triangular S (fun a ha => pos a (sub ha))
    have le : (S.card : ℝ) + 1/3 ≤ √(2*q*p) := by
      have hq := q_pos
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      by_cases h : S.card = 0
      · have one : (1:ℝ) ≤ p := by exact_mod_cast hp
        rw [h, Nat.cast_zero]
        unfold q
        linarith only [one]
      · have one : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
        nlinarith only [one, tri, total]
    linarith only [claim, le]
  · have := Nat.eq_zero_of_not_pos hp
    norm_num [this, zero_count pos]

theorem improve (pos : ∀ a ∈ A, 0 < a) (scan : Scan A)
    {b e d : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hd : 0 ≤ d)
    (old : ∀ p : ℕ, (count A p : ℝ) ≤ envelope b e d p) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*q*c*n) + (2/3)*b*√(U n)
      + (4/5)*e*√(√(U n)) + (d + 131/6) := by
  by_cases hn : 0 < n
  · obtain ⟨L⟩ := scan n hn
    obtain ⟨S, sub, total, claim⟩ := reduced_real L
    have budget (p : ℕ) : (count S p : ℝ) ≤ envelope b e d p := by
      have h : count S p ≤ count A p := card_le_card (filter_subset_filter _ sub)
      exact (Nat.cast_le.mpr h).trans (old p)
    have hq := q_pos
    have h := transfer S (show 0 < q*n by positivity) hb he total budget
    rw [show 2*c*(q*n) = 2*q*c*n by ring] at h
    unfold U
    linarith only [h, claim]
  · have := Nat.eq_zero_of_not_pos hn
    rw [this, zero_count pos, Nat.cast_zero, mul_zero]
    positivity

theorem first (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*q*c*n) + (2/3)*√(2*q*U n) + 130/3 := by
  have hq := q_pos
  have old (p : ℕ) : (count A p : ℝ) ≤ envelope (√(2*q)) 0 (43/2) p := by
    simpa [envelope, Real.sqrt_mul (by positivity : 0 ≤ 2*q)] using basic pos scan p
  have h := improve pos scan (by positivity) (by norm_num) (by norm_num) old n
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*q) (U n)]
  linarith only [h]

private theorem scale_sqrt (x : ℝ) :
    √(2*q*U x) = √(2*q) * √(√(2*q/c)) * √(√x) := by
  have hc := c_pos
  have hq := q_pos
  unfold U T
  rw [show 2*(q*x)/c = 2*q/c*x by ring, Real.sqrt_mul (by positivity : 0 ≤ 2*q/c),
    Real.sqrt_mul (by positivity : 0 ≤ 2*q),
    Real.sqrt_mul (by positivity : 0 ≤ √(2*q/c)), mul_assoc]

theorem second (pos : ∀ a ∈ A, 0 < a) (scan : Scan A) (n : ℕ) :
    (count A n : ℝ) ≤ c*n + √(2*q*c*n) + (2/3)*√(2*q*c*U n)
      + (8/15)*√(2*q*U (U n)) + 391/6 := by
  have hc := c_pos
  have hq := q_pos
  have old (p : ℕ) :
      (count A p : ℝ) ≤ envelope (√(2*q*c)) ((2/3)*√(2*q)*√(√(2*q/c))) (130/3) p := by
    have h := first pos scan p
    rw [scale_sqrt, Real.sqrt_mul (by positivity : 0 ≤ 2*q*c)] at h
    unfold envelope
    linarith only [h]
  have h := improve pos scan (by positivity) (by positivity) (by norm_num) old n
  rw [scale_sqrt, Real.sqrt_mul (by positivity : 0 ≤ 2*q*c) (U n)]
  linarith only [h]

end Triad357.Suffix

#print axioms Triad357.Suffix.small_total
#print axioms Triad357.Suffix.spare_mem
#print axioms Triad357.Suffix.payments
#print axioms Triad357.Suffix.recover
#print axioms Triad357.Suffix.reduced
#print axioms Triad357.Suffix.basic
#print axioms Triad357.Suffix.first
#print axioms Triad357.Suffix.second
