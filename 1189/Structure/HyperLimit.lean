import ShapeFurther
import ShortRatio
import LayerBank

/-!
# A divisor-restricted equivalent by prime-axis elimination

Generate possible least common multiples by the total prime-digit weight.
For each retained least common multiple N use only divisors of N as labels,
and process one digit per prime factor of N, with multiplicity.
-/
namespace E1189.Hyper
open Finset Filter Topology
set_option maxHeartbeats 1800000

section Periods

/-- A dynamic table of (product,cost) pairs. An occurrence of the prime p
has cost p-1. At stage n+1 each existing row can gain at most one child,
as the outstanding cost determines p. -/
def table : ℕ → Finset (ℕ × ℕ)
  | 0 => {(1,0)}
  | n+1 => (table n).biUnion fun t =>
      let p := n+1-t.2+1
      if p.Prime then {(t.1*p,n+1),t} else {t}

def periods (n : ℕ) : Edge := (table n).image Prod.fst

theorem table_mono : Monotone table := by
  apply monotone_nat_of_le_succ
  intro n t ht
  rw [table]
  refine mem_biUnion.mpr ⟨t,ht,?_⟩
  simp only
  split <;> simp

private theorem table_add {N r p : ℕ} (hp : p.Prime) (mem : (N,r) ∈ table r) :
    (N*p,r+(p-1)) ∈ table (r+(p-1)) := by
  have ge := hp.two_le
  have eq : r+(p-1) = r+(p-2)+1 := by omega
  rw [eq,table]
  refine mem_biUnion.mpr ⟨(N,r),table_mono (by omega : r ≤ r+(p-2)) mem,?_⟩
  simp only [show r+(p-2)+1-r+1 = p by omega,if_pos hp]
  exact mem_insert_self _ _

private theorem in_table (J : Finset Short.Ax) (hp : ∀ t ∈ J, t.1.Prime) :
    ((∏ t ∈ J, t.1),∑ t ∈ J, (t.1-1)) ∈ table (∑ t ∈ J, (t.1-1)) := by
  induction J using Finset.induction_on with
  | empty => simp [table]
  | @insert t J ht ih =>
    rw [sum_insert ht,prod_insert ht,add_comm,mul_comm]
    exact table_add (hp _ (mem_insert_self _ _)) (ih (fun i hi => hp _ (mem_insert_of_mem hi)))

private theorem lcm_axis {S : Edge} {p a : ℕ} (hp : p.Prime)
    (dv : p^(a+1) ∣ S.lcm id) : ∃ d ∈ S, p^(a+1) ∣ d := by
  induction S using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at dv
    have le : p ≤ p^(a+1) := Nat.le_self_pow (by omega) _
    have := Nat.le_of_dvd Nat.one_pos dv
    have := hp.two_le
    omega
  | @insert d S hd ih =>
    rw [lcm_insert] at dv
    rcases power_lcm hp (a+1) d (S.lcm id) dv with h|h
    · exact ⟨d,mem_insert_self _ _,h⟩
    obtain ⟨e,he,dve⟩ := ih h
    exact ⟨e,mem_insert_of_mem he,dve⟩

private def axisRow (N p : ℕ) : Finset Short.Ax :=
  (range (N.factorization p)).image fun a => (p,a)

private def axes (N : ℕ) := N.primeFactors.biUnion (axisRow N)

private theorem axes_product {N : ℕ} (hn : N ≠ 0) :
    (∏ t ∈ axes N, t.1) = N := by
  have dis : (↑N.primeFactors : Set ℕ).PairwiseDisjoint (axisRow N) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,eq⟩ := mem_image.mp ht'
    exact ne (congrArg Prod.fst eq).symm
  rw [axes,prod_biUnion dis]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply prod_congr rfl
  intro p _
  rw [axisRow,prod_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
  simp

theorem period_covered {n : ℕ} {S : Edge} (irr : Irred S) (card : S.card = n) :
    S.lcm id ∈ periods n := by
  let N := S.lcm id
  have hn : N ≠ 0 := lcm_ne_zero_iff.mpr
    fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
  have h : ∀ t ∈ axes N, Short.Present S t := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have prime := (Nat.mem_primeFactors.mp hp).1
    exact ⟨prime,lcm_axis (a:=a) prime
      ((prime.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp ha))⟩
  have bound := (Short.costBound irr (axes N) h).2.trans_eq card
  exact mem_image.mpr ⟨_,table_mono bound (in_table (axes N) (fun t ht => (h t ht).1)),
    axes_product hn⟩

end Periods

section Divisors

def divs : List ℕ → Edge
  | [] => {1}
  | p :: ps => let D := divs ps; D ∪ D.image (p * ·)

def tau (N : ℕ) : ℕ :=
  if N = 0 then 0 else ∏ p ∈ N.primeFactors, (N.factorization p + 1)

theorem tau_eq (N : ℕ) : tau N = N.divisors.card := by
  by_cases h : N = 0
  · simp [tau,h]
  · rw [tau,if_neg h,Nat.card_divisors h]

private theorem divs_iff {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) (d : ℕ) :
    d ∈ divs ps ↔ d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simp [divs]
  | cons p ps ih =>
    have prime := hp p (List.mem_cons_self ..)
    specialize ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [divs,List.prod_cons]
    constructor
    · intro hd
      rcases mem_union.mp hd with h|h
      · exact dvd_mul_of_dvd_right ((ih d).mp h) _
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact Nat.mul_dvd_mul_left p ((ih e).mp he)
    · intro dv
      by_cases pd : p ∣ d
      · obtain ⟨e,rfl⟩ := pd
        exact mem_union.mpr (.inr (mem_image.mpr
          ⟨e,(ih e).mpr ((Nat.mul_dvd_mul_iff_left prime.pos).mp dv),rfl⟩))
      · exact mem_union.mpr (.inl ((ih d).mpr
          ((prime.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left dv)))

def factors (N : ℕ) := N.primeFactorsList.reverse

private theorem factors_prime (N : ℕ) : ∀ p ∈ factors N, Nat.Prime p :=
  fun _ hp => Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)

private theorem product_eq {N : ℕ} (hn : N ≠ 0) : (factors N).prod = N :=
  by rw [factors,List.prod_reverse,Nat.prod_primeFactorsList hn]

def labelsOf (N : ℕ) : Edge := (divs (factors N)).filter fun d => 1 < d

theorem mem_labelsOf {N d : ℕ} : d ∈ labelsOf N ↔ d ∣ (factors N).prod ∧ 1 < d := by
  rw [labelsOf,mem_filter,divs_iff (factors_prime N)]

end Divisors

section Elimination

private theorem prod_pos {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hp _ (List.mem_cons_self ..)).pos
      (ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)))

private theorem factor_drop {p T : ℕ} (hp : p.Prime) (ht : T ≠ 0)
    {w : ℕ → ℕ} {d : ℕ} (dv : w d ∣ p*T) :
    let r := p^(T.factorization p+1)
    (¬r*p ∣ w d) ∧ drop w p r d ∣ T := by
  let a := T.factorization p
  have full : p^(a+1) ∣ p*T := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ ((hp.pow_dvd_iff_le_factorization ht).mpr le_rfl)
  constructor
  · intro bad
    have over := dvd_trans bad dv
    rw [←pow_succ,pow_succ',Nat.mul_dvd_mul_iff_left hp.pos] at over
    exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization ht).mp over)
  · simp only [drop]
    split
    · rename_i act
      have pd := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) act
      rw [←Nat.mul_dvd_mul_iff_left hp.pos,Nat.mul_div_cancel' pd]
      exact dv
    · rename_i no
      obtain ⟨e,eq⟩ := dv
      have pe : p ∣ e := by
        by_contra no'
        rw [eq] at full
        exact no (((hp.coprime_iff_not_dvd.mpr no').pow_left _).dvd_of_dvd_mul_right full)
      obtain ⟨f,rfl⟩ := pe
      rw [mul_left_comm (w d)] at eq
      exact ⟨f,mul_left_cancel₀ hp.ne_zero eq⟩

/-- Process just the digits of the proposed period. For each prime,
the remaining factor list gives the digit position. -/
def runFactors : List ℕ → (ℕ → ℕ) → Graph → Graph
  | [], _, G => G
  | p :: ps, w, G =>
    let r := p^(ps.prod.factorization p+1)
    core ((branches w p r G).biUnion fun H => runFactors ps (drop w p r) H)

theorem runFactors_iff {S : Edge} {ps : List ℕ} {w : ℕ → ℕ} {G : Graph}
    (hp : ∀ p ∈ ps, Nat.Prime p) (ok : ∀ d ∈ S, w d ∣ ps.prod) :
    (∃ e ∈ runFactors ps w G, e ⊆ S) ↔ realizable w G S := by
  induction ps generalizing w G with
  | nil =>
    rw [runFactors]
    constructor
    · rintro ⟨e,he,sub⟩
      refine ⟨fun _ => 0,fun x => ⟨e,he,sub,fun d hd => ?_⟩⟩
      have one : w d = 1 := Nat.eq_one_of_dvd_one (ok _ (sub hd))
      simp [one,Int.ModEq]
    · rintro ⟨b,hb⟩
      obtain ⟨e,he,sub,_⟩ := hb 0
      exact ⟨e,he,sub⟩
  | cons p ps ih =>
    have prime := hp _ (List.mem_cons_self ..)
    have rest : ∀ q ∈ ps, Nat.Prime q := fun _ h => hp _ (List.mem_cons_of_mem _ h)
    have ht := (prod_pos rest).ne'
    rw [List.prod_cons] at ok
    let a := ps.prod.factorization p
    have high (d) (hd : d ∈ S) : ¬ p^(a+1)*p ∣ w d :=
      (factor_drop prime ht (ok d hd)).1
    have low (d) (hd : d ∈ S) : drop w p (p^(a+1)) d ∣ ps.prod :=
      (factor_drop prime ht (ok d hd)).2
    rw [runFactors,reduce_min,step_iff prime high,branches_iff prime.pos]
    constructor
    · rintro ⟨e,he,sub⟩
      obtain ⟨H,hH,eh⟩ := mem_biUnion.mp he
      exact ⟨H,hH,(ih rest low).mp ⟨e,eh,sub⟩⟩
    · rintro ⟨H,hH,good⟩
      obtain ⟨e,he,sub⟩ := (ih rest low).mpr good
      exact ⟨e,mem_biUnion.mpr ⟨H,hH,he⟩,sub⟩

end Elimination


section DivisorFrontier

def rawOf (N : ℕ) : Graph :=
  (runFactors (factors N) id (singles (labelsOf N))).filter (· ⊆ labelsOf N)

def frontierOf (N : ℕ) := core (rawOf N)

variable {N : ℕ} {S : Edge}

private theorem rawOf_iff (sub : S ⊆ labelsOf N) :
    (∃ e ∈ rawOf N, e ⊆ S) ↔ Covers S := by
  have ready (d) (hd : d ∈ S) : id d ∣ (factors N).prod :=
    (mem_labelsOf.mp (sub hd)).1
  rw [← singles_iff sub,← runFactors_iff (factors_prime N) ready]
  exact ⟨fun ⟨e,he,es⟩ => ⟨e,(mem_filter.mp he).1,es⟩,
    fun ⟨e,he,es⟩ => ⟨e,mem_filter.mpr ⟨he,es.trans sub⟩,es⟩⟩

private theorem rawOf_cover (mem : S ∈ rawOf N) : Covers S :=
  (rawOf_iff (mem_filter.mp mem).2).mp ⟨S,mem,Subset.refl _⟩

theorem frontierOf_spec (hn : N ≠ 0) :
    S ∈ frontierOf N ↔ Irred S ∧ S.lcm id ∣ N := by
  constructor
  · intro mem
    obtain ⟨hr,minimal⟩ := mem_core.mp mem
    have sub := (mem_filter.mp hr).2
    have irr : Irred S := by
      refine ⟨fun _ hd => (mem_labelsOf.mp (sub hd)).2,rawOf_cover hr,fun T lt cov => ?_⟩
      obtain ⟨e,he,et⟩ := (rawOf_iff (lt.1.trans sub)).mpr cov
      exact lt.2 ((minimal e he (et.trans lt.1)).trans et)
    refine ⟨irr,lcm_dvd fun _ hd => ?_⟩
    exact product_eq hn ▸ (mem_labelsOf.mp (sub hd)).1
  · rintro ⟨irr,dv⟩
    have inside : S ⊆ labelsOf N := by
      intro d hd
      exact mem_labelsOf.mpr ⟨(product_eq hn).symm ▸ dvd_trans (dvd_lcm (f:=id) hd) dv,irr.1 _ hd⟩
    obtain ⟨e,he,sub⟩ := (rawOf_iff inside).mpr irr.2.1
    have necessary (f) (hf : f ∈ rawOf N) (fs : f ⊆ S) : S ⊆ f := by
      by_contra no
      exact irr.2.2 _ ⟨fs,no⟩ (rawOf_cover hf)
    exact mem_core.mpr ⟨(Subset.antisymm sub (necessary _ he sub)) ▸ he,necessary⟩

/-- The irreducible sets of size n with exact least common multiple N. -/
def fiber (n N : ℕ) := (frontierOf N).filter fun S => S.card = n ∧ S.lcm id = N

theorem fiber_spec (hn : N ≠ 0) (n : ℕ) :
    S ∈ fiber n N ↔ Irred S ∧ S.card = n ∧ S.lcm id = N := by
  rw [fiber,mem_filter,frontierOf_spec hn]
  exact ⟨fun ⟨⟨irr,_⟩,card,eq⟩ => ⟨irr,card,eq⟩,
    fun ⟨irr,card,eq⟩ => ⟨⟨irr,eq.dvd⟩,card,eq⟩⟩

end DivisorFrontier


section Clipped

/-- Keep periods with more than D divisors. The additional strict test
against n uses the mandatory divisor 1, which is not an allowed label. -/
def retained (n D : ℕ) :=
  (periods n).filter fun N => N ≠ 0 ∧ max n D < tau N

def divisorSum (n D : ℕ) : ℕ :=
  ∑ N ∈ retained n D, (fiber n N).card

/-- The same count obtained from the full height frontier. -/
def clipped (n D : ℕ) :=
  (layer n (maxValue n)).filter fun S => D < (S.lcm id).divisors.card

theorem clipped_eq (n D : ℕ) : clipped n D = Short.large n D := by
  rw [clipped,layer_eq,Short.large]

private theorem strict_tau {S : Edge} (irr : Irred S) (n : ℕ) (card : S.card = n) :
    n < (S.lcm id).divisors.card := by
  have hn : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
    fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
  rw [←card]
  apply card_lt_card
  refine ssubset_def.mpr ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,hn⟩,?_⟩
  intro sub
  exact (lt_irrefl 1) (irr.1 1 (sub (Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩)))

theorem divisorSum_eq (n D : ℕ) : divisorSum n D = (clipped n D).card := by
  rw [divisorSum]
  have maps : Set.MapsTo (fun S : Edge => S.lcm id) (↑(clipped n D)) (↑(retained n D)) := by
    intro S hs
    obtain ⟨mem,gt⟩ := mem_filter.mp hs
    rw [layer_eq] at mem
    obtain ⟨irr,card,_⟩ := familyAt_spec.mp mem
    have hn : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
      fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
    exact mem_filter.mpr ⟨period_covered irr card,hn,
      by rw [tau_eq]; exact max_lt (strict_tau irr n card) gt⟩
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise maps).symm
  apply sum_congr rfl
  intro N hN
  obtain ⟨_,hn,big⟩ := mem_filter.mp hN
  rw [tau_eq] at big
  apply congrArg Finset.card
  ext S
  rw [fiber_spec hn,clipped,layer_eq,mem_filter,mem_filter,familyAt_spec]
  constructor
  · rintro ⟨irr,card,eq⟩
    refine ⟨⟨⟨irr,card,universal_bound _ _ irr card⟩,?_⟩,eq⟩
    rw [eq]
    exact (le_max_right n D).trans_lt big
  · exact fun ⟨⟨⟨irr,card,_⟩,_⟩,eq⟩ => ⟨irr,card,eq⟩

theorem divisorSum_large (n D : ℕ) : divisorSum n D = (Short.large n D).card := by
  rw [divisorSum_eq,clipped_eq]

theorem exact_divisorSum (n : ℕ) : divisorSum n 0 = numberOfSets n := by
  rw [divisorSum_eq,clipped,layer_eq]
  change (filter _ (familyAt n (maxValue n))).card = (familyAt n (maxValue n)).card
  apply congrArg Finset.card
  exact filter_true_of_mem fun _ mem => by
    obtain ⟨irr,card,_⟩ := familyAt_spec.mp mem
    exact lt_of_le_of_lt (Nat.zero_le _) (strict_tau irr n card)

end Clipped


section Equivalent

/-- The cutoff is obtained from the verified lower-bound bank. -/
def F (n : ℕ) : ℕ := divisorSum n (Short.cutoff Layers.bank n)

theorem F_clipped (n : ℕ) : F n = (clipped n (Short.cutoff Layers.bank n)).card :=
  divisorSum_eq _ _

theorem F_eq (n : ℕ) : F n = Short.tally Layers.bank n :=
  divisorSum_large _ _

theorem F_le (n : ℕ) : F n ≤ numberOfSets n := by
  rw [F_eq]
  exact Short.large_le _ _

theorem F_bound (n : ℕ) : (numberOfSets n - F n) * 2^n ≤ Layers.bank n := by
  rw [F_eq]
  exact Short.tally_bound _ _

theorem F_error (n : ℕ) : numberOfSets n - F n ≤ numberOfSets n / 2^n := by
  rw [F_eq]
  exact Short.tally_error _ Layers.bank_lower _

theorem F_ratio {n : ℕ} (hn : 5 ≤ n) :
    1 - (1/2 : ℝ)^n ≤ (F n : ℝ) / numberOfSets n ∧
      (F n : ℝ) / numberOfSets n ≤ 1 := by
  rw [F_eq]
  exact Short.tally_ratio _ Layers.bank_lower hn

theorem F_limit :
    Tendsto (fun n => (F n : ℝ) / numberOfSets n) atTop (𝓝 1) := by
  simp only [F_eq]
  exact Short.tally_limit _ Layers.bank_lower

theorem total_over_F :
    Tendsto (fun n => (numberOfSets n : ℝ) / F n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using F_limit.inv₀ one_ne_zero

end Equivalent

#print axioms period_covered
#print axioms runFactors_iff
#print axioms frontierOf_spec
#print axioms divisorSum_large
#print axioms exact_divisorSum
#print axioms F_clipped
#print axioms F_eq
#print axioms F_bound
#print axioms F_error
#print axioms F_ratio
#print axioms F_limit
#print axioms total_over_F
end E1189.Hyper
