import Distribution
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Avoiding forbidden pairs on a finite family of alphabets

All arguments use injections between finite sets and rational inequalities.
The weighted criterion is independent of coordinate sizes and of the source
of the forbidden pairs. The last theorems specialize to product bounds
on the numbers of forbidden pairs, including extension of fixed values.
-/

namespace E1189.Gate
open Finset Function
variable {V : Type} [DecidableEq V] [Fintype V]
variable {W : Type} [DecidableEq W] [Inhabited W]

variable (D : V → Finset W) (B : V → V → Finset (W × W))

def SymmetricOn (U : Finset V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ x y, (x,y) ∈ B i j → (y,x) ∈ B j i

def Avoids (S : Finset V) (f : V → W) : Prop :=
  (∀ i ∈ S, f i ∈ D i) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i, f j) ∉ B i j)

noncomputable def goods (S : Finset V) : Finset (V → W) := by
  classical
  exact (Fintype.piFinset (fun i : V => insert default (D i))).filter
    fun f => Avoids D B S f ∧ ∀ i ∉ S, f i = default

theorem goods_iff {f : V → W} {S : Finset V} :
    f ∈ goods D B S ↔ Avoids D B S f ∧ ∀ i ∉ S, f i = default := by
  classical
  rw [goods, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.mpr ?_, h⟩⟩
  intro i
  by_cases hi : i ∈ S
  · exact mem_insert_of_mem (h.1.1 i hi)
  · exact mem_insert.mpr (Or.inl (h.2 i hi))

theorem erase_good {S : Finset V} {f : V → W} (hf : f ∈ goods D B S) (i : V) :
    update f i default ∈ goods D B (S.erase i) := by
  obtain ⟨⟨hval,hpair⟩,hoff⟩ := (goods_iff D B).mp hf
  refine (goods_iff D B).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨h,jm⟩ := mem_erase.mp hj
    rw [update_of_ne h]
    exact hval j jm
  · intro j hj k hk hne
    obtain ⟨h,jm⟩ := mem_erase.mp hj
    obtain ⟨h',km⟩ := mem_erase.mp hk
    rw [update_of_ne h, update_of_ne h']
    exact hpair j jm k km hne
  · intro j hj
    by_cases h : j = i
    · subst j; exact update_self _ _ _
    rw [update_of_ne h]
    exact hoff _ (fun hm => hj (mem_erase.mpr ⟨h,hm⟩))

theorem insert_good {S : Finset V} {i : V} (hs : SymmetricOn B (insert i S))
    {f : V → W} (hf : f ∈ goods D B S) (hi : i ∉ S)
    {x : W} (hx : x ∈ D i) (ok : ∀ j ∈ S, (x,f j) ∉ B i j) :
    update f i x ∈ goods D B (insert i S) := by
  obtain ⟨⟨hval,hpair⟩,hoff⟩ := (goods_iff D B).mp hf
  have diff : ∀ j ∈ S, j ≠ i := by rintro j hj rfl; contradiction
  refine (goods_iff D B).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | h
    · simpa using hx
    · rw [update_of_ne (diff j h)]
      exact hval j h
  · intro j hj k hk hne
    rcases mem_insert.mp hj with rfl | hm
    · rw [update_self,update_of_ne (Ne.symm hne)]
      exact ok k ((mem_insert.mp hk).resolve_left (Ne.symm hne))
    rw [update_of_ne (diff j hm)]
    rcases mem_insert.mp hk with rfl | hn
    · rw [update_self]
      intro bad
      exact ok j hm (hs j hj k hk hne _ _ bad)
    · rw [update_of_ne (diff k hn)]
      exact hpair j hm k hn hne
  · intro j hj
    have h : j ≠ i := fun eq => hj (mem_insert.mpr (Or.inl eq))
    rw [update_of_ne h]
    exact hoff _ (fun hm => hj (mem_insert_of_mem hm))

noncomputable def loss (S : Finset V) (i j : V) :=
  ((goods D B S) ×ˢ D i).filter (fun t => (t.2,t.1 j) ∈ B i j)

theorem loss_card (S : Finset V) (i j : V) :
    (loss D B S i j).card ≤ (goods D B (S.erase j)).card * (B i j).card := by
  rw [← card_product]
  apply card_le_card_of_injOn
    (fun t : (V → W) × W => (update t.1 j default,(t.2,t.1 j)))
  · intro t ht
    obtain ⟨hp,hb⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨erase_good D B (mem_product.mp hp).1 j,hb⟩
  · rintro ⟨f,x⟩ _ ⟨g,y⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨he,rfl,he'⟩ := h
    have hit : f = g := by
      funext k
      by_cases hk : k = j
      · subst k; exact he'
      simpa [hk] using congrFun he k
    exact Prod.ext hit rfl

/-- Extending by coordinate i fails only at a pair incident with i. -/
theorem count_step {S : Finset V} {i : V} (hs : SymmetricOn B (insert i S)) (hi : i ∉ S) :
    (goods D B S).card * (D i).card ≤ (goods D B (insert i S)).card +
      ∑ j ∈ S, (goods D B (S.erase j)).card * (B i j).card := by
  let all := goods D B S ×ˢ D i
  let bad := S.biUnion (loss D B S i)
  have sub : bad ⊆ all := by
    intro t ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hj).1
  have good : (all \ bad).card ≤ (goods D B (insert i S)).card := by
    apply card_le_card_of_injOn (fun t : (V → W) × W => update t.1 i t.2)
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp ha
      exact insert_good D B hs h₁ hi h₂ (fun j hj he =>
        hb (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,he⟩⟩))
    · rintro ⟨f,x⟩ hf ⟨g,y⟩ hg h
      change update f i x = update g i y at h
      have hf' := (goods_iff D B).mp (mem_product.mp (mem_sdiff.mp hf).1).1
      have hg' := (goods_iff D B).mp (mem_product.mp (mem_sdiff.mp hg).1).1
      apply Prod.ext
      · funext k
        by_cases hk : k = i
        · subst k; exact (hf'.2 i hi).trans (hg'.2 i hi).symm
        simpa [hk] using congrFun h k
      · simpa using congrFun h i
  rw [← card_product, ← card_sdiff_add_card_eq_card sub]
  exact Nat.add_le_add good (card_biUnion_le.trans (sum_le_sum fun j _ => loss_card D B S i j))

/-- The permissible growth factors w_i need not be the same across coordinates. -/
def Budget (S : Finset V) (w : V → ℚ) : Prop :=
  ∀ i ∈ S, w i + (∑ j ∈ S.erase i, ((B i j).card : ℚ) / w j) ≤ (D i).card

theorem growth {U : Finset V} (hs : SymmetricOn B U)
    (w : V → ℚ) (pos : ∀ i ∈ U, 0 < w i) (budget : Budget D B U w)
    (S : Finset V) (sub : S ⊆ U) (i : V) (hi : i ∈ S) :
    w i * ((goods D B (S.erase i)).card:ℚ) ≤ (goods D B S).card := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S.erase i
    have sub' : T ⊆ U := (erase_subset i S).trans sub
    have hs' : SymmetricOn B (insert i T) := by
      rw [show insert i T = S from insert_erase hi]
      exact fun j hj k hk => hs j (sub hj) k (sub hk)
    have h := count_step D B hs' (notMem_erase i S)
    rw [show insert i T = S from insert_erase hi] at h
    have hc : ((goods D B T).card:ℚ) * (D i).card ≤ (goods D B S).card +
        ∑ j ∈ T, ((goods D B (T.erase j)).card:ℚ) * (B i j).card := by
      exact_mod_cast h
    have part : T ⊆ U.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1,sub' hj⟩
    have bd : w i + (∑ j ∈ T, ((B i j).card:ℚ) / w j) ≤ (D i).card := by
      apply le_trans _ (budget i (sub hi))
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg part (fun j hj _ =>
        div_nonneg (Nat.cast_nonneg _) (pos j (mem_erase.mp hj).2).le))
    have lo := mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg (α:=ℚ) (goods D B T).card)
    rw [add_mul, sum_mul,mul_comm (↑(D i).card:ℚ)] at lo
    have cost : (∑ j ∈ T, ((goods D B (T.erase j)).card:ℚ) * (B i j).card) ≤
        (∑ j ∈ T, (((B i j).card:ℚ) / w j) * (goods D B T).card) := by
      apply sum_le_sum
      intro j hj
      have hpos := pos j (sub' hj)
      have hg := ih T (erase_ssubset hi) sub' j hj
      apply le_trans _ (mul_le_mul_of_nonneg_left hg
        (div_nonneg (Nat.cast_nonneg (B i j).card) hpos.le))
      rw [← mul_assoc,div_mul_cancel₀ _ hpos.ne', mul_comm]
    change w i * ((goods D B T).card:ℚ) ≤ (goods D B S).card
    linarith only [lo,hc,cost]

theorem weighted_exists {U : Finset V} (hs : SymmetricOn B U)
    (w : V → ℚ) (pos : ∀ i ∈ U, 0 < w i) (budget : Budget D B U w) :
    ∃ f : V → W, Avoids D B U f := by
  have positive : ∀ S ⊆ U, (0:ℚ) < (goods D B S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => default,
        (goods_iff D B).mpr (by simp [Avoids])⟩)
    | @insert i S hi ih =>
      intro sub
      have h := growth D B hs w pos budget (insert i S) sub i (mem_insert_self i _)
      rw [erase_insert hi] at h
      exact (mul_pos (pos i (sub (mem_insert_self i _)))
        (ih ((subset_insert i S).trans sub))).trans_le h
  obtain ⟨f,hf⟩ := card_pos.mp (Nat.cast_pos.mp (positive U (Subset.refl U)))
  exact ⟨f,((goods_iff D B).mp hf).1⟩

def blocked (g : V → W) (i j : V) : Finset W :=
  ((B i j).filter (fun t => t.2 = g j)).image Prod.fst

def remaining (F : Finset V) (g : V → W) (i : V) : Finset W :=
  D i \ F.biUnion (blocked B g i)

omit [DecidableEq V] [Fintype V] [Inhabited W] in
theorem remaining_size (F : Finset V) (g : V → W) (i : V) :
    (D i).card ≤ (remaining D B F g i).card + ∑ j ∈ F, (B i j).card := by
  have sub : D i ⊆ remaining D B F g i ∪ F.biUnion (blocked B g i) := by
    intro x hx
    by_cases b : x ∈ F.biUnion (blocked B g i)
    · exact mem_union.mpr (.inr b)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hx,b⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  exact sum_le_sum (fun j _ => card_image_le.trans (card_filter_le _ _))

/-- Any assignment on F avoiding its internal forbidden pairs extends
to the union if the weighted row budgets hold on the other vertices. -/
theorem weighted_extension {U F : Finset V} (dis : Disjoint U F)
    (hs : SymmetricOn B (U ∪ F)) {g : V → W} (hg : Avoids D B F g)
    (w : V → ℚ) (pos : ∀ i ∈ U, 0 < w i)
    (budget : ∀ i ∈ U, w i + (∑ j ∈ U.erase i, ((B i j).card : ℚ) / w j) +
      (∑ j ∈ F, ((B i j).card : ℚ)) ≤ (D i).card) :
    ∃ f : V → W, Avoids D B (U ∪ F) f ∧ ∀ j ∈ F, f j = g j := by
  have bu : Budget (remaining D B F g) B U w := by
    intro i hi
    have h : ((D i).card:ℚ) ≤ ((remaining D B F g i).card:ℚ) +
        (∑ j ∈ F, ((B i j).card:ℚ)) := by
      exact_mod_cast remaining_size D B F g i
    linarith only [budget i hi, h]
  have sym : SymmetricOn B U :=
    fun i hi j hj => hs i (mem_union_left F hi) j (mem_union_left F hj)
  obtain ⟨a,ha,hb⟩ := weighted_exists _ B sym w pos bu
  let f := fun i => if i ∈ F then g i else a i
  have ff (i) (hi : i ∈ F) : f i = g i := if_pos hi
  have fu (i) (hi : i ∈ U) : f i = a i := if_neg (disjoint_left.mp dis hi)
  have ok (i) (hi : i ∈ U) (j) (hj : j ∈ F) : (f i,f j) ∉ B i j := by
    rw [fu i hi, ff j hj]
    intro he
    exact (mem_sdiff.mp (ha i hi)).2 (mem_biUnion.mpr
      ⟨j,hj,mem_image.mpr ⟨(a i, g j), mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩)
  refine ⟨f, ⟨?_,?_⟩,ff⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [fu i h]
      exact (mem_sdiff.mp (ha i h)).1
    · rw [ff i h]
      exact hg.1 i h
  · intro i hi j hj ne
    rcases mem_union.mp hi with h | h <;> rcases mem_union.mp hj with h' | h'
    · rw [fu i h, fu j h']
      exact hb i h j h' ne
    · exact ok i h j h'
    · exact fun he => ok j h' i h (hs i hi j hj ne _ _ he)
    · rw [ff i h, ff j h']
      exact hg.2 i h j h' ne

/-- Product bound specialized to any fixed boundary F. The value d_i is
a lower bound on the free alphabet remaining after imposing the boundary.
The hypothesis on the sum of ratios also allows different sizes at every
free vertex and may count its own ratio. -/
theorem product_extension {U F : Finset V} (dis : Disjoint U F)
    (hs : SymmetricOn B (U ∪ F)) {g : V → W} (hg : Avoids D B F g)
    (r d : V → ℕ) (pos : ∀ i ∈ U, 0 < d i)
    (bound : ∀ i ∈ U, ∀ j ∈ U ∪ F, i ≠ j → (B i j).card ≤ r i * r j)
    (reserve : ∀ i ∈ U, d i + r i * (∑ j ∈ F, r j) ≤ (D i).card)
    (small : ∀ i ∈ U, 4 * (r i : ℚ) * (∑ j ∈ U, (r j : ℚ) / d j) ≤ d i) :
    ∃ f : V → W, Avoids D B (U ∪ F) f ∧ ∀ j ∈ F, f j = g j := by
  have pd (i) (hi : i ∈ U) : 0 < (d i:ℚ) := Nat.cast_pos.mpr (pos i hi)
  apply weighted_extension D B dis hs hg (fun i => (d i:ℚ)/2)
    (fun i hi => div_pos (pd i hi) (by decide))
  intro i hi
  have rb : (d i:ℚ) + (∑ j ∈ F, ((B i j).card:ℚ)) ≤ (D i).card := by
    have h : d i + (∑ j ∈ F, (B i j).card) ≤ (D i).card := by
      apply le_trans _ (reserve i hi)
      rw [mul_sum]
      exact Nat.add_le_add_left (sum_le_sum fun j hj =>
        bound i hi j (mem_union_right U hj)
          (fun he => disjoint_left.mp dis hi (he.symm ▸ hj))) _
    exact_mod_cast h
  have ub : (∑ j ∈ U.erase i, ((B i j).card:ℚ) / ((d j:ℚ)/2)) ≤
      2 * (r i : ℚ) * (∑ j ∈ U, (r j:ℚ) / d j) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i U) (fun j hj _ =>
      mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (pd j hj).le)))
    apply sum_le_sum
    intro j hj
    obtain ⟨ne,hm⟩ := mem_erase.mp hj
    have hq : ((B i j).card:ℚ) ≤ (r i:ℚ) * r j := by
      exact_mod_cast bound i hi j (mem_union_left F hm) (Ne.symm ne)
    apply (div_le_div_of_nonneg_right hq (div_pos (pd j hm) (by decide)).le).trans
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact le_of_eq (by ring)
  linarith only [rb, ub, small i hi]

#print axioms growth
#print axioms weighted_extension
#print axioms product_extension

end E1189.Gate

