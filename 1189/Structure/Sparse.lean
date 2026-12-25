import HyperTable
import AreaRatio
import ProfileInteger

/-! A relative equivalent with two arithmetic filters on periods.
All computations on periods precede the hypergraph elimination. -/
namespace E1189.Window
open Finset Filter Topology Hyper
set_option maxHeartbeats 2400000

def candidates (n : ℕ) := (Hyper.retained n (simpleCut n)).filter (Envelope.retain n ·)

def sparse (n : ℕ) := ∑ N ∈ candidates n, (fiber n N).card

def survivors (n : ℕ) :=
  (Short.large n (simpleCut n)).filter fun S => Envelope.retain n (S.lcm id)

theorem sum_spec (n : ℕ) : sparse n = (survivors n).card := by
  have maps : Set.MapsTo (fun S : Edge => S.lcm id) (↑(survivors n)) (↑(candidates n)) := by
    intro S hs
    obtain ⟨hS,r⟩ := mem_filter.mp hs
    obtain ⟨mem,big⟩ := mem_filter.mp hS
    obtain ⟨irr,card,_⟩ := familyAt_spec.mp mem
    have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
      fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
    have gt : n < (S.lcm id).divisors.card := by
      rw [← card]
      apply card_lt_card
      refine ssubset_def.mpr ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,nz⟩,?_⟩
      intro sub
      exact (lt_irrefl 1) (irr.1 1 (sub (Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨period_covered irr card,nz,
      by rw [tau_eq]; exact max_lt gt big⟩,r⟩
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise maps).symm
  unfold sparse
  apply sum_congr rfl
  intro N hN
  obtain ⟨hN,r⟩ := mem_filter.mp hN
  obtain ⟨_,nz,big⟩ := mem_filter.mp hN
  rw [tau_eq] at big
  apply congrArg Finset.card
  ext S
  rw [fiber_spec nz,survivors,Short.large,mem_filter,mem_filter,mem_filter,familyAt_spec]
  constructor
  · rintro ⟨irr,card,eq⟩
    refine ⟨⟨⟨⟨irr,card,universal_bound _ _ irr card⟩,?_⟩,?_⟩,eq⟩
    · rw [eq]
      exact (le_max_right _ _).trans_lt big
    · rw [eq]
      exact r
  · exact fun ⟨⟨⟨⟨irr,card,_⟩,_⟩,_⟩,eq⟩ => ⟨irr,card,eq⟩

theorem bounds : ∀ᶠ n in atTop, Hyper.F n ≤ sparse n ∧ sparse n ≤ numberOfSets n := by
  filter_upwards [Envelope.concentration,eventually_ge_atTop 10] with n h hn
  rw [sum_spec, Hyper.F_eq]
  refine ⟨card_le_card ?_,(card_filter_le _ _).trans (Short.large_le ..)⟩
  intro S hs
  obtain ⟨s,b⟩ := mem_filter.mp hs
  have m : S ∈ Envelope.near n := mem_filter.mpr ⟨s,h S hs⟩
  have r := (mem_filter.mp (Envelope.retained_superset hn m)).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,lt_of_le_of_lt (le_cut hn) b⟩,r⟩

theorem sparse_error :
    ∀ᶠ n : ℕ in atTop, (numberOfSets n - sparse n) * 2^n ≤ numberOfSets n := by
  filter_upwards [bounds] with n h
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h.1 _)).trans
    ((Hyper.F_bound n).trans (Layers.bank_lower n))

theorem sparse_equivalent :
    Tendsto (fun n => (numberOfSets n:ℝ) / sparse n) atTop (𝓝 1) := by
  have t : Tendsto (fun n => (sparse n:ℝ) / numberOfSets n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hyper.F_limit tendsto_const_nhds
    · filter_upwards [bounds] with n h
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _)
    filter_upwards [bounds] with n h
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h.2) (Nat.cast_nonneg _)
  simpa only [inv_div,inv_one] using t.inv₀ one_ne_zero

#print axioms sum_spec
#print axioms sparse_error
#print axioms sparse_equivalent
end E1189.Window
