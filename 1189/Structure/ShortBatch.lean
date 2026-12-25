import ShortAvoid

/-! A Hall obstruction made only of labels meeting at most L remaining axes. -/
noncomputable section
namespace E1189.Short
open Finset Expanded
open scoped Classical
set_option maxHeartbeats 1800000

def short (S : Finset ℕ) (J : Finset Ax) (L : ℕ) :=
  S.filter fun d => (footprint J d).Nonempty ∧ (footprint J d).card ≤ L

def batch (S : Finset ℕ) (J : Finset Ax) (L : ℕ) (A : Finset Ax) :=
  (short S J L).filter fun d => footprint J d ⊆ A

def capacity (A : Finset Ax) := ∑ t ∈ A, (t.1-2)

theorem size2 (A : Finset Ax) : (A.biUnion slots2).card = capacity A := by
  have dis : (↑A : Set Ax).PairwiseDisjoint slots2 := by
    intro i _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro s hi hj
    have a := mem_singleton.mp (mem_product.mp hi).1
    have b := mem_singleton.mp (mem_product.mp hj).1
    exact ne (a.symm.trans b)
  rw [card_biUnion dis]
  simp [slots2,capacity]

theorem short_matching {S : Finset ℕ} {J : Finset Ax} {L : ℕ}
    (h : ∀ A ⊆ J, A.Nonempty → (batch S J L A).card ≤ capacity A) :
    ∃ f : ↥(short S J L) → Slot, Function.Injective f ∧
      ∀ y, (f y).1 ∈ footprint J y.val ∧ f y ∈ slots2 (f y).1 := by
  let T := short S J L
  let opt (y : ↥T) := (footprint J y.val).biUnion slots2
  have hall (B : Finset ↥T) : B.card ≤ (B.biUnion opt).card := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    let A := B.biUnion (fun y => footprint J y.val)
    have sub : A ⊆ J := by
      intro t ht
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hy).1
    obtain ⟨x,hx⟩ := hB
    obtain ⟨t,ht⟩ := (mem_filter.mp x.property).2.1
    have ne : A.Nonempty := ⟨t,mem_biUnion.mpr ⟨x,hx,ht⟩⟩
    have card : B.card ≤ (batch S J L A).card := by
      apply card_le_card_of_injOn (fun y : ↥T => y.val) _ Subtype.val_injective.injOn
      intro y hy
      exact mem_filter.mpr ⟨y.property,fun u hu => mem_biUnion.mpr ⟨y,hy,hu⟩⟩
    have above : A.biUnion slots2 ⊆ B.biUnion opt := by
      intro s hs
      obtain ⟨u,hu,su⟩ := mem_biUnion.mp hs
      obtain ⟨y,hy,uy⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨u,uy,su⟩⟩
    exact card.trans ((h A sub ne).trans ((size2 _).symm.le.trans (card_le_card above)))
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  refine ⟨f,inj,fun y => ?_⟩
  obtain ⟨t,ht,hs⟩ := mem_biUnion.mp (ok y)
  rw [mem_singleton.mp (mem_product.mp hs).1]
  exact ⟨ht,hs⟩

theorem long_mass {D : Finset ℕ} {J : Finset Ax} {L : ℕ}
    (hD : D.card < 2^(L+1)) (h : ∀ d ∈ D, L < (footprint J d).card) :
    ∑ d ∈ D, weight J d < 1 := by
  have le (d) (hd : d ∈ D) : weight J d ≤ (1/2 : ℚ)^(L+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (h d hd)
  apply lt_of_le_of_lt (sum_le_sum le)
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,← div_eq_mul_one_div,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast hD

/-- A set of axes with strictly more short labels supported on it than
the sum of the p-2 capacities. -/
theorem batch_exists {S : Finset ℕ} (irr : Irred S) (J : Finset Ax) (ne : J.Nonempty)
    (h : ∀ t ∈ J, t.1.Prime ∧ ∃ d ∈ S, radius t ∣ d) (L : ℕ)
    (big : S.card < 2^(L+1)) :
    ∃ A ⊆ J, A.Nonempty ∧ capacity A < (batch S J L A).card := by
  by_contra! no
  obtain ⟨f,inj,matchF⟩ := short_matching no
  let R := S.filter fun d => ¬(footprint J d).Nonempty
  have sub : R ⊂ S := by
    obtain ⟨t,ht⟩ := ne
    obtain ⟨d,hd,dv⟩ := (h t ht).2
    exact ssubset_def.mpr ⟨filter_subset _ _,fun rev =>
      (mem_filter.mp (rev hd)).2 ⟨t,mem_filter.mpr ⟨ht,dv⟩⟩⟩
  let M := period (elems R)
  have nd (t) (ht : t ∈ J) : ¬ radius t ∣ M := by
    apply power_period (h _ ht).1
    intro d hd dv
    exact (mem_filter.mp (mem_elems.mp hd)).2 ⟨t,mem_filter.mpr ⟨ht,dv⟩⟩
  obtain ⟨a,ha⟩ := irr.2.1
  let b : Slot → ℤ := fun s => if e : ∃ i, f i = s then a (Classical.choose e).val else 0
  have bf i : b (f i) = a i.val := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [b,dif_pos h,inj (Classical.choose_spec h)]
  let D := S.filter fun d => L < (footprint J d).card
  have mass : ∑ d ∈ D, weight J d < 1 := long_mass
    ((card_le_card (filter_subset _ _)).trans_lt big) (fun _ hd => (mem_filter.mp hd).2)
  apply irr.2.2 R sub
  refine ⟨a,fun x => ?_⟩
  obtain ⟨z,xz,es,el⟩ := avoid_long J (fun t ht => (h _ ht).1) M nd x a b D mass
  obtain ⟨d,hd,hit⟩ := ha z
  have dr : d ∈ R := by
    refine mem_filter.mpr ⟨hd,fun hn => ?_⟩
    have small : (footprint J d).card ≤ L :=
      le_of_not_gt fun gt => el d (mem_filter.mpr ⟨hd,gt⟩) hit
    let y : ↥(short S J L) := ⟨d,mem_filter.mpr ⟨hd,hn,small⟩⟩
    obtain ⟨ft,slot⟩ := matchF y
    obtain ⟨tJ,dv⟩ := mem_filter.mp ft
    apply es _ tJ _ slot
    rw [bf]
    exact hit.of_dvd (Int.natCast_dvd_natCast.mpr dv)
  have dvd : d ∣ M := dvd_period (mem_elems.mpr dr)
  exact ⟨d,dr,(xz.of_dvd (Int.natCast_dvd_natCast.mpr dvd)).trans hit⟩

#print axioms batch_exists
end E1189.Short
