import Structure1189

/-! A finite-product criterion for changing the lower coordinates of rows
in a coverability test. It is uniform over all subfamilies of the input. -/

noncomputable section
namespace E1189.Barrier
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {A B L : Type} [Fintype A] {b : ℕ}

private theorem cylinder {V : Finset (A → Fin b)} {i j : A} (ne : i ≠ j)
    (hi : ∀ x ∈ V, ∀ y ∈ V, x i = y i)
    (hj : ∀ x ∈ V, ∀ y ∈ V, x j = y j) :
    V.card * (b*b) ≤ Fintype.card (A → Fin b) := by
  let f : (↥V × Fin b × Fin b) → A → Fin b := fun z t =>
    if t = i then z.2.1 else if t = j then z.2.2 else z.1.val t
  have inj : Function.Injective f := by
    rintro ⟨x,r,s⟩ ⟨y,u,v⟩ eq
    have hr : r = u := by simpa [f] using congrFun eq i
    have hs : s = v := by simpa [f,ne.symm] using congrFun eq j
    have e : x = y := by
      apply Subtype.ext
      funext t
      by_cases ht : t = i
      · subst t
        exact hi x x.property y y.property
      by_cases hu : t = j
      · subst t
        exact hj x x.property y y.property
      simpa [f,ht,hu] using congrFun eq t
    subst y u v
    rfl
  simpa using Fintype.card_le_of_injective f inj

abbrev Word (p : A → ℕ) := ∀ i, Fin (p i)

def Match {p : A → ℕ} (s : Finset A) (a x : Word p) : Prop := ∀ i ∈ s, x i = a i

def group (J : L → Finset A) (S : Finset L) (i : A) :=
  S.filter fun l => J l = {i}

/-- In any cover some digit requires more than p−b unary rows. -/
theorem many {p : A → ℕ} (bp : ∀ i, b ≤ p i) (hb : 0 < b)
    (J : L → Finset A) (S : Finset L) (hs : S.card < b*b)
    (ne : ∀ l ∈ S, (J l).Nonempty) (a : L → Word p)
    (cover : ∀ x : Word p, ∃ l ∈ S, Match (J l) (a l) x) :
    ∃ i, p i - b < (group J S i).card := by
  by_contra! h
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hf (i : A) : ∃ f : Fin b ↪ Fin (p i),
      ∀ t, ∀ l ∈ group J S i, f t ≠ a l i := by
    let R := (group J S i).image fun l => a l i
    have ha : R.card ≤ p i - b := card_image_le.trans (h i)
    have cb : Fintype.card (Fin b) ≤ Fintype.card (↥(Rᶜ : Finset (Fin (p i)))) := by
      have he := bp i
      simp
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cb
    refine ⟨f.trans (Function.Embedding.subtype _), fun t l hl he => ?_⟩
    have hn := mem_compl.mp (f t).property
    apply hn
    exact mem_image.mpr ⟨l,hl,he.symm⟩
  choose f hf using hf
  let V (l : L) : Finset (A → Fin b) := univ.filter fun x =>
    Match (J l) (a l) (fun i => f i (x i))
  let N := Fintype.card (A → Fin b)
  have bound (l : L) (hl : l ∈ S) : (V l).card * (b*b) ≤ N := by
    by_cases h2 : 1 < (J l).card
    · obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp h2
      apply cylinder hne
      · intro x hx y hy
        exact (f i).injective (((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm)
      · intro x hx y hy
        exact (f j).injective (((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm)
    have ho := card_pos.mpr (ne l hl)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (J l).card = 1 by omega)
    have he : V l = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hf i (x i) l (mem_filter.mpr ⟨hl,hi⟩)
        ((mem_filter.mp hx).2 i (by simp [hi]))
    simp [he]
  have hall : (univ : Finset (A → Fin b)) ⊆ S.biUnion V := by
    intro x _
    obtain ⟨l,hl,hx⟩ := cover (fun i => f i (x i))
    exact mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have u : N ≤ ∑ l ∈ S, (V l).card := by
    simpa only [N,card_univ] using ((card_le_card hall).trans card_biUnion_le)
  have hn : 0 < N := Fintype.card_pos
  have e := Nat.mul_le_mul_right (b*b) u
  rw [sum_mul] at e
  have w := e.trans (sum_le_sum bound)
  rw [sum_const,smul_eq_mul,mul_comm S.card] at w
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hs hn)) w

variable {p : A → ℕ} {q : B → ℕ} {J : L → Finset A} {D E : L → Finset B}
  {S T : Finset L} {i : A} {U : Finset B}

/-- Each active row is a pair of boxes, one on the selected axes and one
on the complementary axes. -/
def Realizes (T : Finset L) (J : L → Finset A) (D : L → Finset B)
    (a : L → Word p) (d : L → Word q) : Prop :=
  ∀ x y, ∃ l ∈ T, Match (J l) (a l) x ∧ Match (D l) (d l) y

def Hole (T : Finset L) (J : L → Finset A) (D : L → Finset B)
    (d : L → Word q) (y : Word q) : Prop :=
  ∀ l ∈ T, J l = ∅ → ¬Match (D l) (d l) y

def Marks (S : Finset L) (J : L → Finset A) (D : L → Finset B) (i : A) (v : B) :=
  (group J S i).filter fun l => v ∈ D l

structure Certificate (p : A → ℕ) (b : ℕ) (S : Finset L) (J : L → Finset A)
    (D : L → Finset B) (i : A) (U : Finset B) : Prop where
  positive : 0 < b
  rad : ∀ j, b ≤ p j
  small : S.card < b*b
  other : ∀ j, j ≠ i → (group J S j).card ≤ p j - b
  marks : ∀ v ∈ U, 2 * ((group J S i).card - (p i - b)) < (Marks S J D i v).card

private def live (T : Finset L) (J : L → Finset A) (D : L → Finset B)
    (d : L → Word q) (y : Word q) :=
  T.filter fun l => (J l).Nonempty ∧ Match (D l) (d l) y

private theorem missed_bound (c : Certificate p b S J D i U) (ht : T ⊆ S)
    {a : L → Word p} {d : L → Word q} (r : Realizes T J D a d)
    {y : Word q} (hy : Hole T J D d y) :
    (group J S i \ group J (live T J D d y) i).card ≤
        (group J S i).card - (p i - b) := by
  let R := live T J D d y
  have sub : R ⊆ S := (filter_subset _ _).trans ht
  have sg (j) : group J R j ⊆ group J S j := filter_subset_filter _ sub
  have cover (x : Word p) : ∃ l ∈ R, Match (J l) (a l) x := by
    obtain ⟨l, hl, hx, hit⟩ := r x y
    have ne : (J l).Nonempty := nonempty_iff_ne_empty.mpr (fun e => hy l hl e hit)
    exact ⟨l,mem_filter.mpr ⟨hl,ne,hit⟩,hx⟩
  obtain ⟨j, hj⟩ := many c.rad c.positive J R
    ((card_le_card sub).trans_lt c.small) (fun _ h => (mem_filter.mp h).2.1) a cover
  have he : j = i := by
    by_contra hn
    exact hj.not_ge ((card_le_card (sg j)).trans (c.other j hn))
  subst j
  rw [card_sdiff_of_subset (sg i)]
  exact Nat.sub_le_sub_left hj.le _

/-- All uncovered lower words agree on the protected coordinates. -/
theorem agree (c : Certificate p b S J D i U) (ht : T ⊆ S)
    {a : L → Word p} {d : L → Word q} (r : Realizes T J D a d)
    {y z : Word q} (hy : Hole T J D d y) (hz : Hole T J D d z)
    {v : B} (hv : v ∈ U) : y v = z v := by
  have h := (card_union_le _ _).trans
    (Nat.add_le_add (missed_bound c ht r hy) (missed_bound c ht r hz))
  rw [← two_mul] at h
  obtain ⟨l,hl,hm⟩ := exists_mem_notMem_of_card_lt_card (h.trans_lt (c.marks v hv))
  obtain ⟨hg, hd⟩ := mem_filter.mp hl
  have ly : l ∈ group J (live T J D d y) i := by
    by_contra he
    exact hm (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hg,he⟩)))
  have lz : l ∈ group J (live T J D d z) i := by
    by_contra he
    exact hm (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hg,he⟩)))
  have ey := (mem_filter.mp (mem_filter.mp ly).1).2.2 v hd
  have ez := (mem_filter.mp (mem_filter.mp lz).1).2.2 v hd
  exact ey.trans ez.symm

def Possible (p : A → ℕ) (q : B → ℕ) (T : Finset L)
    (J : L → Finset A) (D : L → Finset B) : Prop :=
  ∃ (a : L → Word p) (d : L → Word q), Realizes T J D a d

private theorem transfer (c : Certificate p b S J D i U) (ht : T ⊆ S)
    (fix : ∀ l ∈ S, (J l).card ≤ 1 → E l = D l)
    (add : ∀ l ∈ S, E l ⊆ D l ∪ U) :
    Possible p q T J D → Possible p q T J E := by
  rintro ⟨a,d,r⟩
  by_cases hh : ∃ z, Hole T J D d z
  · obtain ⟨z,hz⟩ := hh
    let e : L → Word q := fun l v => if v ∈ D l then d l v else z v
    refine ⟨a,e,fun x y => ?_⟩
    by_cases hy : Hole T J D d y
    · obtain ⟨l,hl,hx,hd⟩ := r x y
      refine ⟨l,hl,hx,fun v hv => ?_⟩
      by_cases h : v ∈ D l
      · simpa only [e, if_pos h] using hd v h
      have hu := (mem_union.mp (add l (ht hl) hv)).resolve_left h
      simpa only [e, if_neg h] using agree c ht r hy hz hu
    · unfold Hole at hy
      push Not at hy
      obtain ⟨l,hl,hj,hd⟩ := hy
      refine ⟨l,hl,by simp [hj,Match],fun v hv => ?_⟩
      rw [fix l (ht hl) (by simp [hj])] at hv
      simpa only [e, if_pos hv] using hd v hv
  · refine ⟨a,d,fun x y => ?_⟩
    have hy : ¬Hole T J D d y := fun h => hh ⟨y,h⟩
    unfold Hole at hy
    push Not at hy
    obtain ⟨l,hl,hj,hd⟩ := hy
    refine ⟨l,hl,by simp [hj,Match],?_⟩
    rwa [fix l (ht hl) (by simp [hj])]

/-- Free changes to the certified lower digits of multi-axis rows preserve
coverability, even when testing an arbitrary subfamily with new residues. -/
theorem possible_iff (c : Certificate p b S J D i U) (ht : T ⊆ S)
    (fix : ∀ l ∈ S, (J l).card ≤ 1 → E l = D l)
    (add : ∀ l ∈ S, E l ⊆ D l ∪ U)
    (del : ∀ l ∈ S, D l ⊆ E l ∪ U) :
    Possible p q T J D ↔ Possible p q T J E := by
  have c' : Certificate p b S J E i U := by
    refine ⟨c.positive, c.rad, c.small, c.other, fun v hv => ?_⟩
    have e : Marks S J E i v = Marks S J D i v := by
      refine filter_congr ?_
      intro l hl
      obtain ⟨hl, he⟩ := mem_filter.mp hl
      rw [fix l hl (by simp [he])]
    rw [e]
    exact c.marks v hv
  exact ⟨transfer c ht fix add, transfer c' ht (fun l h h' => (fix l h h').symm) del⟩

#print axioms many
#print axioms agree
#print axioms possible_iff
end E1189.Barrier
