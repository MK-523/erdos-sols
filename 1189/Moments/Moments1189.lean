import Contraction1189
import BoxMember
import PowerAllowance
import ArithmeticGap
import Catalog1189

/-!
# Deterministic global coefficient formula for Erdős 1189

Removing moduli above 2^k loses no irreducible sets. The exact and
asymptotic versions use the same arithmetic functional on different pools.
-/
noncomputable section
namespace E1189.Moments
open Finset Filter Topology Grouped
open scoped Classical
set_option maxHeartbeats 1800000

def cut (V : Finset ℕ) (k : ℕ) := V.filter fun d => d ≤ 2^k

def countOn (V : Finset ℕ) (k : ℕ) : ℕ := (expression (cut V k) k).num.toNat

theorem small {S : Finset ℕ} {k : ℕ} (h : Irred S) (hs : S.card = k) :
    ∀ d ∈ S, d ≤ 2^k := by
  intro d hd
  have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
    fun e he => (Nat.zero_lt_one.trans (h.1 e he)).ne'
  apply (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (dvd_lcm (f := id) hd)).trans
  apply (ArithmeticGap.period_bound h).trans
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem rational_count {V : Finset ℕ} (h : Valid V) (k : ℕ) :
    expression (cut V k) k = (((V.powersetCard k).filter Irred).card : ℚ) := by
  have e : (((cut V k).powersetCard k).filter Irred) = ((V.powersetCard k).filter Irred) := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    constructor
    · exact fun ⟨⟨sub,hc⟩,irr⟩ => ⟨⟨sub.trans (filter_subset _ _),hc⟩,irr⟩
    rintro ⟨⟨sub,hc⟩,irr⟩
    exact ⟨⟨fun d hd => mem_filter.mpr ⟨sub hd,small irr hc d hd⟩,hc⟩,irr⟩
  rw [← e]
  exact expression_eq (fun d hd => h d (mem_filter.mp hd).1) (fun _ hd => (mem_filter.mp hd).2)

theorem countOn_eq {V : Finset ℕ} (h : Valid V) (k : ℕ) :
    countOn V k = ((V.powersetCard k).filter Irred).card := by
  rw [countOn,rational_count h]
  simp

def domain (P : Finset ℕ) := (P.biUnion Nat.divisors).filter fun d => 1 < d

theorem valid_domain (P : Finset ℕ) : Valid (domain P) :=
  fun _ hd => (mem_filter.mp hd).2

theorem inside {P : Finset ℕ} {S : Finset ℕ} (h : Irred S) (hm : S.lcm id ∈ P) :
    S ⊆ domain P := by
  have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
    fun d hd => (Nat.zero_lt_one.trans (h.1 d hd)).ne'
  intro d hd
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hm,Nat.mem_divisors.mpr
    ⟨dvd_lcm (f := id) hd,nz⟩⟩,h.1 d hd⟩

lemma included {n : ℕ} {V : Finset ℕ} :
    ((V.powersetCard n).filter Irred) ⊆ familyAt n (maxValue n) := by
  intro S hS
  obtain ⟨hc,irr⟩ := mem_filter.mp hS
  have e := (mem_powersetCard.mp hc).2
  exact familyAt_spec.mpr ⟨irr,e,universal_bound n S irr e⟩

theorem countOn_le {V : Finset ℕ} (v : Valid V) (n : ℕ) :
    countOn V n ≤ Results.I n := by
  rw [countOn_eq v,Results.original]
  exact card_le_card included

def full (k : ℕ) := (range (2^k+1)).filter fun d => 1 < d

theorem exact_all (k : ℕ) : countOn (full k) k = Catalog.count k := by
  have v : Valid (full k) := fun _ h => (mem_filter.mp h).2
  rw [Catalog.count_eq]
  apply le_antisymm (countOn_le v k)
  rw [countOn_eq v,Results.original]
  unfold numberOfSets countAt
  apply card_le_card
  intro S hS
  obtain ⟨irr,hc,_⟩ := familyAt_spec.mp hS
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,irr⟩
  intro d hd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small irr hc d hd)),irr.1 d hd⟩

lemma survive_mem {n D : ℕ} {S : Finset ℕ} (hs : S ∈ Short.large n D) :
    Irred S ∧ S.card = n ∧ S.lcm id ∈ Hyper.retained n D := by
  obtain ⟨mem,big⟩ := mem_filter.mp hs
  obtain ⟨irr,hc,_⟩ := familyAt_spec.mp mem
  have h := Hyper.period_covered irr hc
  have nz := (Hyper.periods_spec.mp h).1
  have lt : n < (S.lcm id).divisors.card := by
    rw [← hc]
    exact card_lt_card (ssubset_def.mpr
      ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,nz⟩,
      fun sub => (lt_irrefl 1) (irr.1 1 (sub (Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩)))⟩)
  exact ⟨irr,hc,Hyper.retained_spec.mpr ⟨nz,(Hyper.periods_spec.mp h).2,max_lt lt big⟩⟩

def finiteMain (n : ℕ) := countOn (domain (Hyper.retained n (Window.simpleCut n))) n

def supportPool (n : ℕ) := domain (Direct.generated n)

def mainTerm (n : ℕ) := countOn (supportPool n) n

theorem finite_sandwich (n : ℕ) : Window.count n ≤ finiteMain n ∧ finiteMain n ≤ Results.I n := by
  refine ⟨?_,countOn_le (valid_domain _) _⟩
  rw [finiteMain,countOn_eq (valid_domain _),Window.count,Hyper.divisorSum_large]
  apply card_le_card
  intro S hs
  obtain ⟨irr,hc,hm⟩ := survive_mem hs
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inside irr hm,hc⟩,irr⟩

theorem sandwich (n : ℕ) : Direct.total n ≤ mainTerm n ∧ mainTerm n ≤ Results.I n := by
  have hv : Valid (supportPool n) := valid_domain (Direct.generated n)
  refine ⟨?_,countOn_le hv _⟩
  rw [mainTerm,countOn_eq hv,Direct.total_eq,Window.sum_spec]
  apply card_le_card
  intro S hs
  obtain ⟨hS,keep⟩ := mem_filter.mp hs
  obtain ⟨irr,hc,hm⟩ := survive_mem hS
  have m : S.lcm id ∈ Direct.generated n := by
    rw [Direct.generated_eq]
    exact mem_filter.mpr ⟨hm,keep⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inside irr m,hc⟩,irr⟩

def typical (n : ℕ) :=
  (((Direct.words (Direct.symbols n) (allowance n)).biUnion fun w =>
    (Direct.decode n w).divisors).filter fun d => 1 < d)

theorem membership (n d : ℕ) :
    d ∈ typical n ↔ 1 < d ∧
      (∀ p, d.factorization p ≠ 0 → p ∈ Envelope.primes (n+1) ∧ d.factorization p ≤ n+1) ∧
      ((Envelope.primes (n+1)).filter fun p =>
        Direct.readEntry n p [] < d.factorization p).card ^ 32 ≤ n^15 := by
  unfold typical
  rw [box_iff_with,admissibleWith,allowance_iff]

theorem valid_typical (n : ℕ) : Valid (typical n) :=
  fun d hd => ((membership n d).mp hd).1

theorem support_subset : ∀ᶠ n in atTop, supportPool n ⊆ typical n := by
  filter_upwards [covers_budget] with n hn
  intro d hd
  obtain ⟨hd,gt⟩ := mem_filter.mp hd
  obtain ⟨N,hN,div⟩ := mem_biUnion.mp hd
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hN).1
  have hw' := Direct.mem_words.mp hw
  exact mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨w,Direct.mem_words.mpr ⟨hw'.1.trans hn,hw'.2⟩,div⟩,gt⟩

def deterministic (n : ℕ) := countOn (typical n) n

theorem finite_error {n : ℕ} (hn : 10 ≤ n) :
    finiteMain n ≤ Results.I n ∧ (Results.I n - finiteMain n) * 2^n ≤ Results.I n :=
  ⟨(finite_sandwich n).2, (Nat.mul_le_mul_right _
    (Nat.sub_le_sub_left (finite_sandwich n).1 _)).trans (Results.relative_error hn).2⟩

lemma bounded {V W : Finset ℕ} (hv : Valid V) (hw : Valid W) (h : V ⊆ W) (n : ℕ) :
    countOn V n ≤ countOn W n := by
  rw [countOn_eq hv,countOn_eq hw]
  apply card_le_card
  intro S hs
  obtain ⟨hs,irr⟩ := mem_filter.mp hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans h,card⟩,irr⟩

theorem typical_sandwich :
    ∀ᶠ n in atTop, Direct.total n ≤ deterministic n ∧ deterministic n ≤ Results.I n := by
  filter_upwards [support_subset] with n sub
  exact ⟨(sandwich n).1.trans (bounded (valid_domain (Direct.generated n))
    (valid_typical n) sub n),countOn_le (valid_typical n) n⟩

theorem relative_error :
    ∀ᶠ n in atTop, deterministic n ≤ Results.I n ∧
      (Results.I n - deterministic n)*2^n ≤ Results.I n := by
  filter_upwards [typical_sandwich,Results.direct_error] with n h he
  exact ⟨h.2,(Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h.1 _)).trans he.2⟩

theorem forward :
    Tendsto (fun n => (deterministic n : ℝ) / Results.I n) atTop (𝓝 1) := by
  have lim : Tendsto (fun n => (Direct.total n : ℝ) / Results.I n) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using Results.direct_limit.inv₀ one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [typical_sandwich] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _)
  filter_upwards [typical_sandwich] with n h
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h.2) (Nat.cast_nonneg _)

theorem equivalent :
    Tendsto (fun n => (Results.I n : ℝ) / deterministic n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using forward.inv₀ one_ne_zero

theorem catalog_error :
    ∀ᶠ k : ℕ in atTop, deterministic k ≤ Catalog.count k ∧
      (Catalog.count k - deterministic k)*2^k ≤ Catalog.count k := by
  simp_rw [Catalog.count_eq]
  exact relative_error

theorem catalog_limit :
    Tendsto (fun k => (deterministic k : ℝ) / Catalog.count k) atTop (𝓝 1) := by
  simp_rw [Catalog.count_eq]
  exact forward

#print axioms rational_count
#print axioms exact_all
#print axioms membership
#print axioms finite_error
#print axioms catalog_error
#print axioms catalog_limit
end E1189.Moments
