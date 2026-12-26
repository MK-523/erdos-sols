import SparsePop
import WordSum
import MarkSupport

/-!
# Two signed coefficient sums and two binary digit sums
The integer arguments to pop are nonnegative and have disjoint blocks.
No support polynomial or coverability query is used in the definition.
-/
noncomputable section
namespace E1189.Binary
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 1500000

def integer (x : ℚ) := x.num.toNat

def readout (m : ℕ) (x : ℚ) := Pure.pop ((2^m-1) * integer x)

def formula (V : Finset ℕ) (k : ℕ) : ℕ :=
  let m := width k
  let u := packed V k m 1
  let v := packed V k m 2
  (readout m u - readout m (v-u)) / m

def bundle (V : Finset ℕ) (k m : ℕ) (f : Finset ℕ → ℕ) :=
  ∑ S ∈ V.powersetCard k, (2^(2*m))^(address S) * f S

lemma integral {V : Finset ℕ} (hv : Valid V) (k m s : ℕ) :
    packed V k m s = (bundle V k m (hits k s) : ℚ) := by
  rw [packed_eq,bundle,Nat.cast_sum]
  refine sum_congr rfl fun S hS => ?_
  have h : Valid S := fun d hd => hv d ((mem_powersetCard.mp hS).1 hd)
  rw [Moments.z_eq h,Nat.cast_mul]
  rfl

lemma gap {V : Finset ℕ} (hv : Valid V) (k m : ℕ) :
    packed V k m 2 - packed V k m 1 = (bundle V k m (extra k) : ℚ) := by
  rw [integral hv,integral hv]
  simp only [bundle,Nat.cast_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  have h : hits k 1 S ≤ hits k 2 S := card_le_card (Moments.spare_le _ _)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,extra,Nat.cast_sub h,mul_sub]

lemma readout_sum {V : Finset ℕ} {k m : ℕ} {f : Finset ℕ → ℕ}
    (h : ∀ S ∈ V.powersetCard k, f S < 2^m) :
    readout m (bundle V k m f : ℚ) = ∑ S ∈ V.powersetCard k, mark m (f S) := by
  have num (n : ℕ) : integer (n:ℚ) = n := by simp [integer]
  rw [readout,num]
  exact sparse_pop _ address f m address_injective h

theorem formula_eq {V : Finset ℕ} {k : ℕ} (hv : Valid V)
    (hb : ∀ d ∈ V, d ≤ 2^k) :
    formula V k = ((V.powersetCard k).filter Irred).card := by
  have h1 := hits_lt hb (s:=1) (by decide)
  have h2 := hits_lt hb (s:=2) (by decide)
  have hex : ∀ S ∈ V.powersetCard k, extra k S < 2^(width k) :=
    fun S hS => lt_of_le_of_lt (Nat.sub_le _ _) (h2 S hS)
  simp only [formula]
  rw [gap hv,integral hv,readout_sum h1,readout_sum hex,mark_total hv,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (show 0 < width k by unfold width; omega)]

def value (V : Finset ℕ) (k : ℕ) := formula (Moments.cut V k) k

theorem agrees {V : Finset ℕ} (hv : Valid V) (k : ℕ) :
    value V k = Moments.evaluate V k := by
  have v : Valid (Moments.cut V k) := fun _ hd => hv _ (mem_filter.mp hd).1
  have b : ∀ d ∈ Moments.cut V k, d ≤ 2^k := fun _ hd => (mem_filter.mp hd).2
  rw [value,formula_eq v b,Moments.evaluate,Moments.expression_eq v b]
  simp

theorem exact_all (k : ℕ) : value (Moments.full k) k = Catalog.count k := by
  rw [agrees (show Valid (Moments.full k) from fun _ h => (mem_filter.mp h).2)]
  exact Moments.exact_all k

def approxCount (k : ℕ) := value (Grouped.typical k) k

theorem same (k : ℕ) : approxCount k = Moments.mainTerm k :=
  agrees (Grouped.valid_typical k) k

theorem relative_error :
    ∀ᶠ k : ℕ in atTop, approxCount k ≤ Catalog.count k ∧
      (Catalog.count k - approxCount k)*2^k ≤ Catalog.count k := by
  simp_rw [same]
  exact Moments.catalog_error

theorem equivalent :
    Tendsto (fun k => (approxCount k : ℝ) / Catalog.count k) atTop (𝓝 1) := by
  simp_rw [same]
  exact Moments.catalog_limit

theorem finite_error {k : ℕ} (hk : 10 ≤ k) :
    let v := value (Grouped.domain (Hyper.retained k (Window.simpleCut k))) k
    v ≤ Catalog.count k ∧ (Catalog.count k - v) * 2^k ≤ Catalog.count k := by
  simp only [agrees (Grouped.valid_domain _)]
  exact Moments.finite_error hk

#print axioms sparse_pop
#print axioms address_injective
#print axioms packed_eq
#print axioms gap
#print axioms formula_eq
#print axioms exact_all
#print axioms relative_error
#print axioms equivalent
#print axioms finite_error
end E1189.Binary
