import GroupedCount
import RecordBound

/-!
# An explicit positive class with 352,716 different irreducible sets

First build a chain with radices twenty copies of 2 followed by 3,3,3,5,7,17.
Each of the sixteen 17-tags carries all twenty binary digits. The last
eleven moduli are any eleven of 176715 * 2^i, 0 ≤ i ≤ 20. All choices have
the same grouping key, even those omitting the largest modulus of the chain.
-/
namespace E1189.Grouped.Example63
open Finset Chain Barrier Expanded
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def binary : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => binary n ∪ {2^(n+1)}

private lemma binary_base (n : ℕ) : Base (2^n) (binary n) := by
  induction n with
  | zero => simpa only [binary,pow_zero] using Chain.start
  | succ n ih =>
    have step : Step (2^n) 2 {2^(n+1)} := by
      refine ⟨by decide,by simp,?_,?_⟩
      · intro d hd
        rw [mem_singleton.mp hd,pow_succ]
      · intro d hd
        rw [mem_singleton.mp hd,pow_succ]
        exact split_tag ih.pos
    rw [binary,pow_succ]
    exact step.extend ih

private lemma addLayer {D p : ℕ} {U C : Finset ℕ}
    (base : Base D U) (prime : Nat.Prime p) (size : C.card+1 = p)
    (divs : ∀ d ∈ C, d ∣ D*p ∧ ¬d ∣ D) : Base (D*p) (U ∪ C) := by
  have step : Step D p C := ⟨prime.one_lt,size,fun d hd => (divs d hd).1,
    fun d hd => Layers.separates base.pos prime ((Layers.layer_iff base.pos prime).mpr (divs d hd))⟩
  exact step.extend base

def earlier : Finset ℕ :=
  binary 20 ∪ {3,6} ∪ {9,18} ∪ {27,54} ∪ {5,10,15,20} ∪ {7,14,21,28,35,42}

def tags : Finset ℕ :=
  ({1,3,5,7,9,15,21,27,35,45,63,105,135,189,315,945} : Finset ℕ).image
    (fun d => 2^20 * 17 * d)

def front := earlier ∪ tags

def row (i : ℕ) := 176715 * 2^i
def pool := (range 21).image row
def initial := insert (row 20) ((range 10).image row)

theorem front_card : front.card = 52 := by decide +kernel
theorem pool_card : pool.card = 21 := by decide +kernel
theorem initial_card : initial.card = 11 := by decide +kernel
theorem initial_sub : initial ⊆ pool := by decide +kernel

private theorem front_base : Base (2^20 * 3 * 3 * 3 * 5 * 7 * 17) front := by
  unfold front earlier
  apply addLayer (p:=17) _ (by decide) (by decide +kernel) (by decide +kernel)
  apply addLayer (p:=7) _ (by decide) (by decide +kernel) (by decide +kernel)
  apply addLayer (p:=5) _ (by decide) (by decide +kernel) (by decide +kernel)
  apply addLayer (p:=3) _ (by decide) (by decide +kernel) (by decide +kernel)
  apply addLayer (p:=3) _ (by decide) (by decide +kernel) (by decide +kernel)
  apply addLayer (p:=3) _ (by decide) (by decide +kernel) (by decide +kernel)
  exact binary_base _

theorem first_irred : Irred (front ∪ initial) := by
  let tail := (range 10).image row
  have b : Base (2^20 * 3 * 3 * 3 * 5 * 7 * 17 * 11) (front ∪ tail) :=
    addLayer front_base (by decide) (by decide +kernel) (by decide +kernel)
  have eq : front ∪ initial = insert (row 20) (front ∪ tail) := by
    ext d
    simp only [tail,initial,mem_union,mem_insert]
    tauto
  rw [eq]
  exact Layers.close b (by decide) (by decide +kernel)

def A : Finset Digit := {(17,0),(11,0)}
def B : Finset Digit := ((range 20).image fun j => (2,j)) ∪
  {(3,0),(3,1),(3,2),(5,0),(7,0)}
def i : ↥A := ⟨(17,0),by decide⟩
def j : ↥A := ⟨(11,0),by decide⟩
def V := front ∪ pool

private def ps : List ℕ := List.replicate 20 2 ++ [3,3,3,5,7,17,11]

private theorem listed_all : ∀ d ∈ V, Listed A B d := by
  have divides : ∀ d ∈ V, d ∣ ps.prod := by decide +kernel
  have prime : ∀ p ∈ ps, Nat.Prime p := by decide +kernel
  have powers : ∀ p ∈ ps, ∀ j ∈ range (ps.count p), (p,j) ∈ A ∪ B := by decide +kernel
  intro d hd t ht hdv
  have h : t.2 < ps.prod.factorization t.1 :=
    (ht.pow_dvd_iff_le_factorization (by decide : ps.prod ≠ 0)).mp (hdv.trans (divides d hd))
  rw [Layers.count_factor prime] at h
  have hm := List.count_pos_iff.mp (Nat.zero_lt_of_lt h)
  exact powers t.1 hm t.2 (mem_range.mpr h)

private lemma ij (x : ↥A) : x = i ∨ x = j := by
  rcases mem_insert.mp x.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

theorem example_data : Data A B 8 V := by
  refine ⟨⟨by decide +kernel,by decide +kernel,?_⟩,?_,listed_all,by decide,?_⟩
  · exact disjoint_left.mpr (by decide +kernel : ∀ ⦃a⦄, a ∈ A → a ∈ B → False)
  · exact (by decide +kernel : ∀ d ∈ V, 1 < d)
  · intro x
    rcases ij x with rfl|rfl <;> decide

private theorem small : ∀ d ∈ earlier, support A d = ∅ := by decide +kernel
private theorem unary : ∀ d ∈ tags, support A d = {i} := by decide +kernel
private theorem both : ∀ d ∈ pool, support A d = univ := by decide +kernel
private theorem powers_two : ∀ d ∈ tags, 2^20 ∣ d := by decide +kernel
private theorem rest : ∀ d ∈ pool, ∀ v ∈ B, v.1 ≠ 2 → radius v ∣ d := by decide +kernel

theorem front_fixed : front ⊆ fixed A V := by
  intro d hd
  refine mem_filter.mpr ⟨mem_union_left _ hd,?_⟩
  rcases mem_union.mp hd with he|ht
  · simp [small d he]
  simp [unary d ht]

theorem pool_moves : pool ⊆ moving A V := by
  intro d hd
  refine mem_filter.mpr ⟨mem_union_right _ hd,?_⟩
  rw [both d hd,card_univ,Fintype.card_coe]
  decide

private theorem gmem {X : Type} {s : Finset ℕ} {J : ℕ → Finset X} {a : X} {d : ℕ} :
    d ∈ group J s a ↔ d ∈ s ∧ J d = {a} := mem_filter

private theorem all_marks {X Y : Type} {s : Finset ℕ} {J : ℕ → Finset X}
    {D : ℕ → Finset Y} {a : X} {x : Y} (h : ∀ d ∈ group J s a, x ∈ D d) :
    Marks s J D a x = group J s a := filter_true_of_mem h

private theorem anchor : group (support A) front i = tags := by
  ext d
  rw [gmem]
  constructor
  · rintro ⟨hd,he⟩
    rcases mem_union.mp hd with h|h
    · simp [small d h] at he
    exact h
  exact fun h => ⟨mem_union_right _ h,unary d h⟩

private theorem other : group (support A) front j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨hd,he⟩ := gmem.mp hd
  rcases mem_union.mp hd with h|h
  · simp [small d h] at he
  rw [unary d h] at he
  exact (by decide : i ≠ j) (singleton_inj.mp he)

private theorem unique : heavy A 8 front = {i} := by
  have n : tags.card = 16 := by decide +kernel
  ext x
  rcases ij x with rfl|rfl
  · simp only [heavy,mem_filter,mem_univ,true_and,anchor,n,mem_singleton]
    decide
  simp only [heavy,mem_filter,mem_univ,true_and,other,card_empty,mem_singleton]
  decide

theorem free_binary (x : ↥B) (hx : x.val.1 = 2) : x ∈ free A B 8 front := by
  have hp : ∀ v ∈ B, v.1 = 2 → radius v ∣ 2^20 := by decide +kernel
  have marks : Marks front (support A) (support B) i x = tags := by
    refine (all_marks ?_).trans anchor
    rw [anchor]
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _,(hp _ x.property hx).trans (powers_two _ hd)⟩
  rw [free,if_pos (by rw [unique,card_singleton])]
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun y hy => ?_⟩
  rw [unique,mem_singleton] at hy
  rw [hy,anchor,marks,show tags.card = 16 by decide +kernel]
  decide

theorem key_equal {d e : ℕ} (hd : d ∈ pool) (he : e ∈ pool) :
    key A B 8 front d = key A B 8 front e := by
  have hn : (free A B 8 front).Nonempty :=
    ⟨⟨(2,0),by decide⟩,free_binary _ rfl⟩
  have eq : support B d \ free A B 8 front = support B e \ free A B 8 front := by
    ext x
    rw [mem_sdiff,mem_sdiff]
    by_cases hx : x.val.1 = 2
    · simp [free_binary x hx]
    have h1 : x ∈ support B d := mem_filter.mpr ⟨mem_univ _,rest d hd _ x.property hx⟩
    have h2 : x ∈ support B e := mem_filter.mpr ⟨mem_univ _,rest e he _ x.property hx⟩
    simp [h1,h2]
  rw [key,key,if_pos hn,if_pos hn,eq,both d hd,both e he]

theorem all_irred {T : Finset ℕ} (ht : T ∈ pool.powersetCard 11) :
    Irred (front ∪ T) ∧ (front ∪ T).card = 63 := by
  obtain ⟨sub,hcard⟩ := mem_powersetCard.mp ht
  have used := sub.trans pool_moves
  have f := Finset.equivOfCardEq (initial_card.trans hcard.symm)
  refine ⟨(invariant example_data front_fixed (initial_sub.trans pool_moves) used
    (by rw [front_card,initial_card]; decide) f
    (fun x => key_equal (initial_sub x.property) (sub (f x).property))).mp first_irred,?_⟩
  rw [card_union_of_disjoint (separate front_fixed used),front_card,hcard]

def family := (pool.powersetCard 11).image fun T => front ∪ T

theorem family_size : family.card = 352716 := by
  have a {T} (h : T ∈ pool.powersetCard 11) : (front ∪ T) \ front = T := by
    have dis := separate front_fixed ((mem_powersetCard.mp h).1.trans pool_moves)
    ext d
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun hd => ⟨Or.inr hd,fun hm => disjoint_left.mp dis hm hd⟩⟩
  rw [family,card_image_of_injOn,card_powersetCard,pool_card]
  · decide +kernel
  intro x hx y hy h
  change front ∪ x = front ∪ y at h
  exact (a hx).symm.trans (by rw [h,a hy])

theorem family_irred (S : Finset ℕ) (hs : S ∈ family) : Irred S ∧ S.card = 63 := by
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
  exact all_irred ht

#print axioms key_equal
#print axioms family_size
#print axioms family_irred

open BlockCount

theorem moving_eq : moving A V = pool := by
  refine Subset.antisymm (fun d hd => ?_) pool_moves
  exact (mem_union.mp (mem_filter.mp hd).1).resolve_left fun he =>
    (mem_filter.mp hd).2.not_ge (mem_filter.mp (front_fixed he)).2

private lemma one_key {K : Type} [DecidableEq K] {X : Finset ℕ} {f : ℕ → K}
    (hx : X.card = 21) (hk : ∀ {d e}, d ∈ X → e ∈ X → f d = f e) :
    records X f 11 = 1 := by
  let Z := X.image f
  have hh {x y : ↥Z} : x = y := by
    apply Subtype.ext
    obtain ⟨d,hd,ed⟩ := mem_image.mp x.property
    obtain ⟨e,he,ee⟩ := mem_image.mp y.property
    exact ed.symm.trans ((hk hd he).trans ee)
  let _ : Subsingleton ↥Z := ⟨fun _ _ => hh⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  let j : ↥Z := ⟨f a,mem_image_of_mem _ ha⟩
  have eq (x : ↥Z) : classes X f x = X := by
    apply filter_true_of_mem
    intro d hd
    exact congrArg Subtype.val (show (⟨f d,mem_image_of_mem f hd⟩ : ↥Z) = x from hh)
  apply card_eq_one.mpr
  refine ⟨fun _ => 11, eq_singleton_iff_unique_mem.mpr ⟨mem_histograms.mpr ⟨?_,?_⟩,?_⟩⟩
  · intro x
    simp only [eq,hx]
    decide
  · exact Fintype.sum_subsingleton (fun _ : ↥Z => (11:ℕ)) j
  · intro r hr
    funext x
    exact (Fintype.sum_subsingleton r x).symm.trans (mem_histograms.mp hr).2

theorem one_record : records (moving A V) (key A B 8 front) 11 = 1 := by
  rw [moving_eq]
  exact one_key pool_card key_equal

theorem batch_size : batch A B 8 V front 11 = 352716 := by
  rw [batch_eq example_data front_fixed (by rw [front_card]; decide),moving_eq]
  have he (T) (ht : T ∈ pool.powersetCard 11) : ArithmeticGap.score (front ∪ T) = 1 := by
    have h := (all_irred ht).1
    rw [ArithmeticGap.score_eq h.1,if_pos h]
  rw [sum_congr rfl he,sum_const,card_powersetCard,pool_card,smul_eq_mul,mul_one]
  decide +kernel

#print axioms one_record
#print axioms batch_size

end E1189.Grouped.Example63
