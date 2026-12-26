import ListEntropy
/-!
A local credit inequality for arbitrary valid lists, with a transfer of two
units from a four-term suffix to its three-term tail.
-/
open Finset Count357
open scoped Classical
noncomputable section
namespace Joint357
set_option maxHeartbeats 1200000

variable {n k : ℕ} {S : ℕ → ℤ} {w : ℤ → ℕ}

def upper (n : ℕ) : Finset ℤ := (Ioc (n/2) n).image (fun i : ℕ => (i:ℤ))

structure Credit (n k : ℕ) (S : ℕ → ℤ) (w : ℤ → ℕ) : Prop where
  large : ∀ j < k, (n:ℤ) < 2*step S j → 12 ≤ w (step S j)
  medium : ∀ i, i+1 < k → (n:ℤ) < 3*step S i → 2*step S (i+1) ≤ n →
    12 ≤ w (S (i+2)-S i)
  pair : ∀ i, i+1 < k → (n:ℤ) < 4*step S i → 3*step S (i+1) ≤ n →
    6 ≤ w (S (i+2)-S i)
  base : ∀ x : ℤ, 3*n < 5*x → x ≤ n → 4 ≤ w x
  high : ∀ x : ℤ, 81*n < 128*x → x ≤ n → 6 ≤ w x
  quad : ∀ i, i+4 ≤ k → 3*(n:ℤ) < 4*(S (i+4)-S i) →
    32*(S (i+4)-S i) ≤ 27*n → 8 ≤ w (S (i+4)-S i)

def fiber (n : ℕ) (S : ℕ → ℤ) (j : ℕ) : Finset ℤ :=
  ((range (j+1)).image (fun i => S (j+1)-S i)) ∩ upper n

lemma slot {i j : ℕ} (hi : i ≤ j) (l : (n:ℤ) < 2*(S (j+1)-S i))
    (r : S (j+1)-S i ≤ n) : S (j+1)-S i ∈ fiber n S j :=
  mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,
    mem_image.mpr ⟨(S (j+1)-S i).toNat, mem_Ioc.mpr (by omega), by omega⟩⟩

lemma two {x y : ℤ} {A : Finset ℤ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    w x + w y ≤ ∑ z ∈ A, w z := by
  have sub : ({x,y} : Finset ℤ) ⊆ A := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  simpa [hne] using sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun _ _ _ => Nat.zero_le _)

lemma rise (g : Good n k S) {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) : S i ≤ S j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := (g.2.1 j jk).1
    unfold step at h
    exact (ih (by omega)).trans (by omega)

lemma takeLongest (g : Good n k S) {j : ℕ} (jk : j < k)
    (late : (n:ℤ) < S (j+1)) (small : 3*step S j ≤ n) :
    ∃ i, 0 < i ∧ i+2 ≤ j ∧ S (j+1)-S i ≤ n ∧ (n:ℤ) < S (j+1)-S (i-1) := by
  let A := (range (j+1)).filter (fun i => S (j+1)-S i ≤ n)
  have h : A.Nonempty := ⟨j,mem_filter.mpr ⟨by simp,(g.2.1 j jk).2⟩⟩
  let i := A.min' h
  obtain ⟨a,b⟩ := mem_filter.mp (min'_mem A h)
  change S (j+1)-S i ≤ n at b
  have a' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp a)
  have pos : 0 < i := by
    by_contra! he
    have e : i = 0 := by omega
    rw [e,g.1] at b
    omega
  have hi : (n:ℤ) < S (j+1)-S (i-1) := by
    by_contra! no
    have hh : i ≤ i-1 := min'_le A _ (mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩)
    omega
  refine ⟨i,pos,?_,b,hi⟩
  have h₁ := g.2.2.1 (i-1) j (by omega) jk
  rw [step, Nat.sub_add_cancel pos] at h₁
  by_contra! bad
  rcases show i = j ∨ i+1 = j by omega with e|e
  · rw [e] at hi h₁; unfold step at small h₁; omega
  · have h₂ := g.2.2.1 i j (by omega) jk
    rw [step,e] at h₂
    simp only [step] at *
    omega

def starts (S : ℕ → ℤ) (n d j : ℕ) : Prop :=
  (n:ℤ) < (d:ℤ)*step S j ∧ (j = 0 ∨ (d:ℤ)*step S (j-1) ≤ n)


lemma smallCredit (g : Good n k S) (c : Credit n k S w) {j : ℕ} (jk : j < k)
    (late : (n:ℤ) < S (j+1)) (small : 3*step S j ≤ n)
    (nz : ¬ starts S n 4 j) : 12 ≤ ∑ x ∈ fiber n S j, w x := by
  obtain ⟨i,ip,ij,xn,earlier⟩ := takeLongest g jk late small
  have l := g.2.2.1 (i-1) i (by omega) (by omega)
  rw [step, Nat.sub_add_cancel ip] at l
  have a := g.2.2.1 i (i+1) (by omega) (by omega)
  have b := g.2.2.1 i (i+2) (by omega) (by omega)
  have ab := rise g (show i+2+1 ≤ j+1 by omega) jk
  have p := (g.2.1 i (by omega)).1
  have ly : 3*(n:ℤ) < 5*(S (j+1)-S (i+1)) ∨ j=i+2 := by
    by_cases e : j=i+2
    · exact Or.inr e
    have d := g.2.2.1 i (i+3) (by omega) (by omega)
    have cd := rise g (show i+3+1 ≤ j+1 by omega) jk
    left; simp only [step, Nat.add_assoc, Nat.reduceAdd] at *; omega
  have xx : 3*(n:ℤ) < 4*(S (j+1)-S i) := by simp only [step, Nat.add_assoc, Nat.reduceAdd] at *; omega
  have yy : (n:ℤ) < 2*(S (j+1)-S (i+1)) := by simp only [step, Nat.add_assoc, Nat.reduceAdd] at *; omega
  have yn : S (j+1)-S (i+1) ≤ n := by unfold step at p; omega
  have xy : S (j+1)-S i ≠ S (j+1)-S (i+1) := by unfold step at p; omega
  refine le_trans ?_ (two (w:=w) (slot (by omega : i ≤ j) (by omega) xn)
    (slot (by omega : i+1 ≤ j) yy yn) xy)
  have six := c.high _ (by omega : 81*(n:ℤ) < 128*(S (j+1)-S i)) xn
  by_cases z : j=i+2
  · have hp : (n:ℤ) < 4*step S j := by
      have e := g.2.2.1 (i+1) j (by omega) jk
      rw [z] at e earlier ⊢
      simp only [step, Nat.add_assoc, Nat.reduceAdd] at *
      omega
    have hq : (n:ℤ) < 4*step S (i+1) := by
      by_contra! bad
      apply nz
      exact ⟨by simpa using hp, Or.inr (by rw [show j-1=i+1 by omega]; simpa using bad)⟩
    subst j
    have h := c.pair (i+1) jk hq small
    exact Nat.le_trans (by decide : 12 ≤ 6+6) (Nat.add_le_add six h)
  have four := c.base _ (ly.resolve_right z) yn
  by_cases h : 81*(n:ℤ) < 128*(S (j+1)-S (i+1))
  · have := c.high _ h yn; omega
  have j3 : j = i+3 := by
    by_contra! ne
    have d := g.2.2.1 i (i+3) (by omega) (by omega)
    have e := g.2.2.1 i (i+4) (by omega) (by omega)
    have de := rise g (show i+4+1 ≤ j+1 by omega) jk
    simp only [step, Nat.add_assoc, Nat.reduceAdd] at *
    omega
  subst j
  have d := g.2.2.1 i (i+3) (by omega) jk
  have eight := c.quad i jk xx (by simp only [step, Nat.add_assoc, Nat.reduceAdd] at *; omega)
  exact Nat.le_trans (by decide : 12 ≤ 8+4) (Nat.add_le_add eight four)
#print axioms smallCredit

lemma endpoint (g : Good n k S) (c : Credit n k S w) {j : ℕ} (jk : j < k)
    (late : (n:ℤ) < S (j+1)) (nc : ¬ starts S n 3 j)
    (nz : ¬ starts S n 4 j) : 12 ≤ ∑ x ∈ fiber n S j, w x := by
  by_cases lg : (n:ℤ) < 2*step S j
  · exact (c.large j jk lg).trans
      (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
        (slot (le_refl j) lg (g.2.1 j jk).2))
  by_cases sm : 3*step S j ≤ n
  · exact smallCredit g c jk late sm nz
  have hh : j ≠ 0 ∧ (n:ℤ) < 3*step S (j-1) := by
    simp only [starts, Nat.cast_ofNat, not_and, not_or, not_le] at nc
    exact nc (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.1
  change ¬ (n:ℤ) < 2*step S (i+1) at lg
  have low : (n:ℤ) < 3*step S i := hh.2
  have ord := g.2.2.1 i (i+1) (by omega) jk
  have md := c.medium i jk low (by omega)
  refine md.trans (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
    (slot (j:=i+1) (show i ≤ i+1 by omega) ?_ ?_))
  all_goals unfold step at *; omega

lemma disjointFiber (g : Good n k S) :
    Set.PairwiseDisjoint (↑(range k) : Set ℕ) (fiber n S) := by
  intro j hj b hb ne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp hy).1
  have q := g.2.2.2 i (j+1) a (b+1) (mem_range.mp hi) (mem_range.mp hj)
    (mem_range.mp ha) (mem_range.mp hb) (e.trans f.symm)
  exact ne (Nat.succ.inj q.2)

lemma firstOnly (g : Good n k S) (d : ℕ) :
    ((range k).filter (starts S n d)).card ≤ 1 := by
  have exc (j b : ℕ) (hj : starts S n d j) (hb : starts S n d b)
      (bk : b < k) (jb : j < b) : False := by
    have small : (d:ℤ)*step S (b-1) ≤ n := hb.2.resolve_left (by omega)
    have le : step S j ≤ step S (b-1) := by
      rcases (show j ≤ b-1 by omega).eq_or_lt with e|e
      · rw [e]
      · exact (g.2.2.1 j _ e (by omega)).le
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left le (Int.natCast_nonneg d)).trans small)) hj.1
  rw [card_le_one]
  intro j hj b hb
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  obtain ⟨h3,h4⟩ := mem_filter.mp hb
  exact le_antisymm (le_of_not_gt (exc b j h4 h2 (mem_range.mp h1)))
    (le_of_not_gt (exc j b h2 h4 (mem_range.mp h3)))

def early (n k : ℕ) (S : ℕ → ℤ) := (range k).filter (fun j => S (j+1) ≤ n)

lemma grow (g : Good n k S) (i : ℕ) (hi : i < k) : (i:ℤ)+1 ≤ step S i := by
  induction i with
  | zero => simpa using (g.2.1 0 hi).1
  | succ i ih =>
    have := g.2.2.1 i (i+1) (by omega) hi
    have h := ih (by omega)
    omega

lemma triangular (g : Good n k S) (i : ℕ) (hi : i ≤ k) :
    (i:ℤ)*((i:ℤ)+1) ≤ 2*S i := by
  induction i with
  | zero => simp [g.1]
  | succ i ih =>
    have := grow g i hi
    unfold step at this
    rw [Nat.cast_succ]
    linarith only [this,ih (by omega)]

lemma earlyBound (g : Good n k S) : (early n k S).card^2 ≤ 2*n := by
  let E := early n k S
  by_cases h : E.Nonempty
  · let j := E.max' h
    have lt : E.card ≤ j+1 := by
      have sub : E ⊆ range (j+1) := fun a ha => mem_range.mpr (Nat.lt_succ_iff.mpr (le_max' E a ha))
      simpa using card_le_card sub
    have hj : j ∈ early n k S := max'_mem _ h
    obtain ⟨a,b⟩ := mem_filter.mp hj
    have hh := triangular g (j+1) (mem_range.mp a)
    have lim : ((j+1:ℕ):ℤ)^2 ≤ 2*n := by
      nlinarith only [hh,b,Int.natCast_nonneg (j+1)]
    exact (Nat.pow_le_pow_left lt 2).trans (by exact_mod_cast lim)
  · have e : early n k S = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [e]

/-- All endpoints can be funded except the short prefix and two possible boundary terms. -/
theorem funding (g : Good n k S) (c : Credit n k S w) :
    12*k ≤ (∑ x ∈ upper n, w x) + 12*(early n k S).card + 24 := by
  let D := early n k S ∪ (range k).filter (starts S n 3) ∪ (range k).filter (starts S n 4)
  let A := range k \ D
  have d : D.card ≤ (early n k S).card + 2 := by
    have h := card_union_le (early n k S) ((range k).filter (starts S n 3))
    unfold D
    exact (card_union_le _ _).trans (by have := firstOnly g 3; have := firstOnly g 4; omega)
  have ak : k ≤ A.card + D.card := by
    have h : range k ⊆ A ∪ D := by
      intro j hj
      by_cases e : j ∈ D
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,e⟩)
    simpa using (card_le_card h).trans (card_union_le _ _)
  have pay : 12*A.card ≤ ∑ x ∈ upper n, w x := by
    calc
      12*A.card = ∑ _ ∈ A, (12:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ A, ∑ x ∈ fiber n S j, w x := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
        simp only [D,early,mem_union,mem_filter,h1,true_and,not_or,not_le] at h2
        exact endpoint g c (mem_range.mp h1) h2.1.1 h2.1.2 h2.2
      _ = ∑ x ∈ A.biUnion (fiber n S), w x := by
        have dis : Set.PairwiseDisjoint (A : Set ℕ) (fiber n S) := by
          intro i hi j hj ne
          exact disjointFiber g (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne
        exact (sum_biUnion dis).symm
      _ ≤ ∑ x ∈ upper n, w x := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp h).2
  omega

#print axioms earlyBound
#print axioms funding
end Joint357
