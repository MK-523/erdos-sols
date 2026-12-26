import Contraction1189
import Grouped1189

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

def evaluate (V : Finset ℕ) (k : ℕ) : ℕ := (expression (cut V k) k).num.toNat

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

theorem evaluate_eq {V : Finset ℕ} (h : Valid V) (k : ℕ) :
    evaluate V k = ((V.powersetCard k).filter Irred).card := by
  rw [evaluate,rational_count h]
  simp

theorem agrees {V : Finset ℕ} (h : Valid V) (k : ℕ) :
    evaluate V k = Grouped.countOn V k :=
  (evaluate_eq h k).trans (Grouped.countOn_eq h k).symm

def full (k : ℕ) := (range (2^k+1)).filter fun d => 1 < d

theorem exact_all (k : ℕ) : evaluate (full k) k = Catalog.count k := by
  have v : Valid (full k) := fun _ h => (mem_filter.mp h).2
  rw [agrees v,Catalog.count_eq]
  apply le_antisymm (Grouped.countOn_le v k)
  rw [Grouped.countOn_eq v,Results.original]
  unfold numberOfSets countAt
  apply card_le_card
  intro S hS
  obtain ⟨irr,hc,_⟩ := familyAt_spec.mp hS
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,irr⟩
  intro d hd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small irr hc d hd)),irr.1 d hd⟩

def mainTerm (n : ℕ) := evaluate (typical n) n

lemma mainTerm_eq (k : ℕ) : mainTerm k = Grouped.deterministic k :=
  agrees (valid_typical k) k

theorem catalog_error :
    ∀ᶠ k : ℕ in atTop, mainTerm k ≤ Catalog.count k ∧
      (Catalog.count k - mainTerm k)*2^k ≤ Catalog.count k := by
  simp_rw [Catalog.count_eq,mainTerm_eq]
  exact Grouped.relative_error

theorem catalog_limit :
    Tendsto (fun k => (mainTerm k : ℝ) / Catalog.count k) atTop (𝓝 1) := by
  simp_rw [Catalog.count_eq,mainTerm_eq]
  exact Grouped.forward

theorem reciprocal_limit :
    Tendsto (fun k => (Catalog.count k : ℝ) / mainTerm k) atTop (𝓝 1) := by
  simp_rw [Catalog.count_eq,mainTerm_eq]
  exact Grouped.equivalent

def finite (k : ℕ) := evaluate (domain (Hyper.retained k (Window.simpleCut k))) k

theorem finite_error {k : ℕ} (hk : 10 ≤ k) :
    finite k ≤ Catalog.count k ∧ (Catalog.count k - finite k) * 2^k ≤ Catalog.count k := by
  rw [finite,agrees (valid_domain _),Catalog.count_eq]
  exact Grouped.finite_error hk

#print axioms z_eq
#print axioms spare_lt
#print axioms elem_eq
#print axioms spread_eq
#print axioms expression_eq
#print axioms rational_count
#print axioms agrees
#print axioms exact_all
#print axioms Grouped.membership
#print axioms finite_error
#print axioms catalog_error
#print axioms catalog_limit
#print axioms reciprocal_limit
end E1189.Moments
