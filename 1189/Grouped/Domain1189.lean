import GroupedCount
import PackedFamily
import PoolScale
import RecordBound

/-! A single divisor pool, independent of any candidate set. The same
formula is exact on a larger pool. Only the smaller pool uses concentration. -/

noncomputable section
namespace E1189.Grouped
open Finset Expanded Barrier Filter Topology
open scoped Classical
set_option maxHeartbeats 1200000

def axes (V : Finset ℕ) := V.biUnion PackedFamily.positions

theorem axis_prime {V : Finset ℕ} (h : Valid V) {a : Digit} (ha : a ∈ axes V) :
    a.1.Prime := by
  obtain ⟨d,hd,hm⟩ := mem_biUnion.mp ha
  exact ((PackedFamily.mem_positions (Nat.zero_lt_one.trans (h d hd)).ne' a).mp hm).1

def floorSize (n : ℕ) := n.sqrt + 1

def upper (V : Finset ℕ) (n : ℕ) :=
  (axes V).filter fun a => floorSize n ≤ a.1

def lower (V : Finset ℕ) (n : ℕ) := axes V \ upper V n

lemma scale (n : ℕ) : n < floorSize n * floorSize n := by
  simpa only [floorSize,sq] using Nat.lt_succ_sqrt' n

theorem setup {V : Finset ℕ} (v : Valid V) (n : ℕ) :
    Data (upper V n) (lower V n) (floorSize n) V := by
  refine ⟨⟨?_,?_,?_⟩,v,?_,Nat.succ_pos _,?_⟩
  · exact fun a ha => axis_prime v (mem_filter.mp ha).1
  · exact fun a ha => axis_prime v (mem_sdiff.mp ha).1
  · exact disjoint_sdiff_self_right
  · intro d hd a hp hh
    have mem : a ∈ axes V := mem_biUnion.mpr ⟨d,hd,
      (PackedFamily.mem_positions (Nat.zero_lt_one.trans (v d hd)).ne' a).mpr ⟨hp,hh⟩⟩
    by_cases e : a ∈ upper V n
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem,e⟩)
  exact fun i => (mem_filter.mp i.property).2

def countOn (V : Finset ℕ) (n : ℕ) :=
  formula (upper V n) (lower V n) (floorSize n) V n

theorem countOn_eq {V : Finset ℕ} (v : Valid V) (n : ℕ) :
    countOn V n = ((V.powersetCard n).filter Irred).card :=
  formula_eq (setup v n) (scale n)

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

theorem exact_all (n : ℕ) : countOn (domain (Hyper.periods n)) n = Results.I n := by
  apply le_antisymm (countOn_le (valid_domain _) n)
  rw [countOn_eq (valid_domain _),Results.original]
  unfold numberOfSets countAt
  apply card_le_card
  intro S hS
  obtain ⟨irr,hc,_⟩ := familyAt_spec.mp hS
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨inside irr (Hyper.period_covered irr hc),hc⟩,irr⟩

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

#print axioms exact_all
#print axioms sandwich
end E1189.Grouped

