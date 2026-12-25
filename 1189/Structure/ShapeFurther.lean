import Minimum1189

/-!
# Hypergraph elimination for irreducible covering sets

Starting with a hypergraph of singleton supports, eliminate one prime-power
digit at a time. Each step combines branches having disjoint footprints
on the labels that still see that digit. Keep inclusion-minimal edges.
No residue or common period is used by the recurrence itself.
-/

namespace E1189.Hyper
open Finset
set_option maxHeartbeats 2000000

section Digits

variable {x y : ℤ} {r c p a m : ℕ}

private theorem quotient (hr : 0 < r) :
    x ≡ y [ZMOD (↑(r*c) : ℤ)] ↔
    x ≡ y [ZMOD (↑r : ℤ)] ∧ x / r ≡ y / r [ZMOD (↑c : ℤ)] := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have sub (h : x ≡ y [ZMOD (↑r : ℤ)]) :
      y - x = (r : ℤ) * (y / r - x / r) := by
    change x % r = y % r at h
    rw [mul_sub]
    have v := Int.emod_add_mul_ediv y r
    have w := Int.emod_add_mul_ediv x r
    omega
  constructor
  · intro h
    have h' := h.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right r c))
    refine ⟨h',?_⟩
    rw [Int.modEq_iff_dvd, sub h', Nat.cast_mul, mul_dvd_mul_iff_left hr'] at h
    exact Int.modEq_iff_dvd.mpr h
  · rintro ⟨h,h'⟩
    rw [Int.modEq_iff_dvd, sub h, Nat.cast_mul, mul_dvd_mul_iff_left hr']
    exact Int.modEq_iff_dvd.mp h'

private def digit (hp : p.Prime) (a : ℕ) (z : ℤ) : Fin p :=
  ⟨((z / ↑(p^a : ℕ)) % (p:ℤ)).toNat, by
    have pp := hp.pos
    have := Int.emod_lt_of_pos (z / ↑(p^a : ℕ)) (Int.natCast_pos.mpr hp.pos)
    omega⟩

private theorem digit_iff (hp : p.Prime) :
    digit hp a x = digit hp a y ↔
      x / ↑(p^a : ℕ) ≡ y / ↑(p^a : ℕ) [ZMOD (p:ℤ)] := by
  have pp : (0:ℤ) < p := Int.natCast_pos.mpr hp.pos
  rw [Fin.ext_iff]
  simp only [digit,Int.ModEq]
  have := Int.emod_nonneg (x / ↑(p^a : ℕ)) pp.ne'
  have := Int.emod_nonneg (y / ↑(p^a : ℕ)) pp.ne'
  omega

private theorem digit_full (hp : p.Prime) (hit : p^(a+1) ∣ m)
    (top : ¬ p^(a+1)*p ∣ m) :
    x ≡ y [ZMOD (m:ℤ)] ↔
      x ≡ y [ZMOD (↑(m/p) : ℤ)] ∧ digit hp a x = digit hp a y := by
  obtain ⟨c,rfl⟩ := hit
  have cop : p.Coprime c := hp.coprime_iff_not_dvd.mpr
    (fun h => top (Nat.mul_dvd_mul_left _ h))
  have eq : p^(a+1)*c/p = p^a*c := by
    rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have hp' : 0 < p^a := Nat.pow_pos hp.pos
  rw [eq,pow_succ, mul_assoc, quotient hp', quotient hp', digit_iff, Nat.cast_mul]
  rw [← Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop)]
  tauto

private theorem choose_lift {L : ℕ} (hp : p.Prime) (hlo : p^a ∣ L) (hhi : ¬ p^(a+1) ∣ L)
    (z : ℤ) (b : Fin p) :
    ∃ z' : ℤ, z ≡ z' [ZMOD (L:ℤ)] ∧ digit hp a z' = b := by
  let lift (i : Fin p) := z + ↑(i.val * L : ℕ)
  have step (i : Fin p) : z ≡ lift i [ZMOD (L:ℤ)] := by
    unfold lift
    rw [Int.modEq_iff_dvd, add_sub_cancel_left, Int.natCast_dvd_natCast]
    exact dvd_mul_left _ _
  have inj : Function.Injective (fun i : Fin p => digit hp a (lift i)) := by
    intro i j eq
    have both := ((step i).symm.trans (step j)).of_dvd (Int.natCast_dvd_natCast.mpr hlo)
    have e : lift i ≡ lift j [ZMOD (↑(p^(a+1):ℕ):ℤ)] := by
      rw [pow_succ, quotient (Nat.pow_pos hp.pos)]
      exact ⟨both,(digit_iff hp).mp eq⟩
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (Expanded.different hp hhi h j.isLt e).elim
    · exact Fin.ext h
    · exact (Expanded.different hp hhi h i.isLt e.symm).elim
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj b
  exact ⟨lift i,step i,hi⟩

end Digits


abbrev Edge := Finset ℕ
abbrev Graph := Finset Edge

/-- Remove all edges containing a smaller edge of the same graph. -/
def core (F : Graph) : Graph := F.filter fun e => ∀ f ∈ F, f ⊆ e → e ⊆ f

theorem mem_core {F : Graph} {e : Edge} :
    e ∈ core F ↔ e ∈ F ∧ ∀ f ∈ F, f ⊆ e → e ⊆ f := mem_filter

theorem shrink {F : Graph} {e : Edge} (he : e ∈ F) :
    ∃ f ∈ core F, f ⊆ e := by
  let T := F.filter (· ⊆ e)
  obtain ⟨f,hf,hmin⟩ := exists_min_image T Finset.card
    ⟨e,mem_filter.mpr ⟨he,Subset.refl e⟩⟩
  obtain ⟨mem,sub⟩ := mem_filter.mp hf
  refine ⟨f,mem_core.mpr ⟨mem,fun g hg gs => ?_⟩,sub⟩
  exact (eq_of_subset_of_card_le gs (hmin g (mem_filter.mpr ⟨hg,gs.trans sub⟩))).ge

/-- A profile is accepted on S when every integer hits at least one
whole edge of the profile supported by S. Only used in the proof. -/
def realizable (w : ℕ → ℕ) (F : Graph) (S : Edge) : Prop :=
  ∃ b : ℕ → ℤ, ∀ x : ℤ, ∃ e ∈ F, e ⊆ S ∧ ∀ d ∈ e, x ≡ b d [ZMOD (w d:ℤ)]

private theorem core_iff {w : ℕ → ℕ} {F : Graph} {S : Edge} :
    realizable w (core F) S ↔ realizable w F S := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun x => ?_⟩
    obtain ⟨e,he,sub,all⟩ := h x
    exact ⟨e,(mem_core.mp he).1,sub,all⟩
  · rintro ⟨b,h⟩
    refine ⟨b,fun x => ?_⟩
    obtain ⟨e,he,sub,all⟩ := h x
    obtain ⟨f,hf,small⟩ := shrink he
    exact ⟨f,hf,small.trans sub,fun d hd => all d (small hd)⟩

/-- Width of each label after eliminating the digit of radius r. -/
def drop (w : ℕ → ℕ) (p r : ℕ) (d : ℕ) := if r ∣ w d then w d / p else w d

/-- No label still using r may occur in two different branches. -/
def separated {p : ℕ} (w : ℕ → ℕ) (r : ℕ) (B : Fin p → Graph) : Prop :=
  ∀ i j : Fin p, ∀ e ∈ B i, ∀ f ∈ B j, ∀ d ∈ e, d ∈ f → r ∣ w d → i = j

instance {p : ℕ} (w : ℕ → ℕ) (r : ℕ) (B : Fin p → Graph) :
    Decidable (separated w r B) := by unfold separated; infer_instance

/-- The union of one selected edge in each branch. -/
def join {I : Type} [Fintype I] [DecidableEq I] (B : I → Graph) : Graph :=
  (Fintype.piFinset B).image (fun e => univ.biUnion e)

/-- Branches are subhypergraphs. The output is invariant under permutations
of the branches. Inactive labels may be shared without any restriction. -/
def step (w : ℕ → ℕ) (p r : ℕ) (F : Graph) : Finset Graph :=
  let choices := Fintype.piFinset (fun _ : Fin p => F.powerset)
  (choices.filter (separated w r)).image (fun B => core (join B))

theorem mem_step {w : ℕ → ℕ} {p r : ℕ} {F G : Graph} :
    G ∈ step w p r F ↔ ∃ B : Fin p → Graph,
      (∀ i, B i ⊆ F) ∧ separated w r B ∧ core (join B) = G := by
  simp only [step,mem_image,mem_filter,Fintype.mem_piFinset,mem_powerset,and_assoc]

theorem mem_join {I : Type} [Fintype I] [DecidableEq I] {B : I → Graph} {g : Edge} :
    g ∈ join B ↔ ∃ e : I → Edge, (∀ i, e i ∈ B i) ∧ univ.biUnion e = g := by
  simp only [join,mem_image,Fintype.mem_piFinset]


section Step

variable {w : ℕ → ℕ} {p a : ℕ} {F : Graph} {S : Edge}

theorem drop_dvd (w : ℕ → ℕ) (_hp : p.Prime) (a d : ℕ) :
    drop w p (p^(a+1)) d ∣ w d := by
  unfold drop
  split
  · rename_i h
    exact Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h)
  exact dvd_refl _

theorem drop_avoids (_hp : p.Prime) {d : ℕ} (top : ¬p^(a+1)*p ∣ w d) :
    ¬p^(a+1) ∣ drop w p (p^(a+1)) d := by
  unfold drop
  split
  · rename_i h
    have pd := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h
    rw [Nat.dvd_div_iff_mul_dvd pd, Nat.mul_comm]
    exact top
  assumption

private theorem split_hit (hp : p.Prime) {d : ℕ} {x y : ℤ} (top : ¬p^(a+1)*p ∣ w d) :
    x ≡ y [ZMOD (w d:ℤ)] ↔ x ≡ y [ZMOD (drop w p (p^(a+1)) d:ℤ)] ∧
      (p^(a+1) ∣ w d → digit hp a x = digit hp a y) := by
  by_cases key : p^(a+1) ∣ w d
  · simpa only [drop,if_true,key,true_implies] using
      (digit_full (x:=x) (y:=y) hp key top)
  simp [drop,key]

private theorem lift_joint (hp : p.Prime) (h : ∀ d ∈ S, ¬p^(a+1)*p ∣ w d)
    (z : ℤ) (b : Fin p) :
    ∃ z' : ℤ, digit hp a z' = b ∧
      ∀ d ∈ S, z ≡ z' [ZMOD (drop w p (p^(a+1)) d : ℤ)] := by
  let v := drop w p (p^(a+1))
  let l := p^a :: elems (S.image v)
  have lo : p^a ∣ period l := dvd_period (List.mem_cons.mpr (.inl rfl))
  have hi : ¬p^(a+1) ∣ period l := by
    apply power_period hp
    intro m hm
    rcases List.mem_cons.mp hm with rfl|him
    · intro dv
      have bad := Nat.le_of_dvd (Nat.pow_pos hp.pos) dv
      exact (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a))) bad
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_elems.mp him)
    exact drop_avoids hp (h d hd)
  obtain ⟨z',zz',hb⟩ := choose_lift hp lo hi z b
  refine ⟨z',hb,fun d hd => zz'.of_dvd (Int.natCast_dvd_natCast.mpr ?_)⟩
  exact dvd_period (List.mem_cons.mpr (.inr (mem_elems.mpr (mem_image.mpr ⟨d,hd,rfl⟩))))

private theorem color_of_sep (hp : p.Prime) {B : Fin p → Graph}
    (sep : separated w (p^(a+1)) B) (d : ℕ) :
    ∃ i : Fin p, ∀ j, ∀ e ∈ B j, d ∈ e → p^(a+1) ∣ w d → j = i := by
  by_cases found : ∃ i, ∃ e ∈ B i, d ∈ e
  · obtain ⟨i,e,he,hd⟩ := found
    exact ⟨i,fun j f hf hz key => sep j i f hf e he d hz hd key⟩
  exact ⟨⟨0,hp.pos⟩,fun j f hf hz _ => (found ⟨j,f,hf,hz⟩).elim⟩

/-- Eliminating one digit preserves the existence of a cover for every
allowable support S simultaneously. -/
theorem step_iff (hp : p.Prime) (h : ∀ d ∈ S, ¬p^(a+1)*p ∣ w d) :
    realizable w F S ↔ ∃ G ∈ step w p (p^(a+1)) F,
      realizable (drop w p (p^(a+1))) G S := by
  let v := drop w p (p^(a+1))
  constructor
  · rintro ⟨b,hb⟩
    let B (i : Fin p) := F.filter fun e =>
      ∀ d ∈ e, p^(a+1) ∣ w d → digit hp a (b d) = i
    have sep : separated w (p^(a+1)) B := by
      intro i j e he f hf d de df key
      exact ((mem_filter.mp he).2 d de key).symm.trans ((mem_filter.mp hf).2 d df key)
    refine ⟨core (join B),mem_step.mpr ⟨B,fun _ => filter_subset _ _,sep,rfl⟩,
      core_iff.mpr ⟨b,fun x => ?_⟩⟩
    have hit (i : Fin p) : ∃ e ∈ B i, e ⊆ S ∧ ∀ d ∈ e, x ≡ b d [ZMOD (v d:ℤ)] := by
      obtain ⟨y,di,heq⟩ := lift_joint hp h x i
      obtain ⟨e,he,sub,all⟩ := hb y
      have parts (d : ℕ) (hd : d ∈ e) := (split_hit hp (h d (sub hd))).mp (all d hd)
      exact ⟨e,mem_filter.mpr ⟨he,fun d hd key => ((parts d hd).2 key).symm.trans di⟩,
        sub,fun d hd => (heq d (sub hd)).trans (parts d hd).1⟩
    choose e he sub all using hit
    refine ⟨univ.biUnion e,mem_join.mpr ⟨e,he,rfl⟩,
      biUnion_subset_iff_forall_subset.mpr (fun i _ => sub i),fun d hd => ?_⟩
    obtain ⟨i,_,de⟩ := mem_biUnion.mp hd
    exact all i d de
  · rintro ⟨G,hG,hreal⟩
    obtain ⟨B,hB,sep,rfl⟩ := mem_step.mp hG
    obtain ⟨b,hb⟩ := core_iff.mp hreal
    choose color hc using color_of_sep hp sep
    choose b' hdig hs using fun d => lift_joint hp h (b d) (color d)
    refine ⟨b',fun x => ?_⟩
    obtain ⟨g,hg,sub,all⟩ := hb x
    obtain ⟨e,he,rfl⟩ := mem_join.mp hg
    let i := digit hp a x
    have emb : e i ⊆ univ.biUnion e := fun d hd => mem_biUnion.mpr ⟨i,mem_univ _,hd⟩
    refine ⟨e i,hB i (he i),emb.trans sub,fun d hd => ?_⟩
    have ds := sub (emb hd)
    exact (split_hit hp (h d ds)).mpr
      ⟨(all d (emb hd)).trans (hs d d ds),fun key =>
        (hc d i (e i) (he i) hd key).trans (hdig d).symm⟩

end Step


section Packing
variable {p r : ℕ} {D S : Edge} {F : Graph} {w : ℕ → ℕ}

private theorem join_iff {I : Type} [Fintype I] [DecidableEq I] {B : I → Graph} :
    realizable w (join B) S ↔
      ∃ b : ℕ → ℤ, ∀ x : ℤ, ∀ i, ∃ e ∈ B i, e ⊆ S ∧ ∀ d ∈ e, x ≡ b d [ZMOD (w d:ℤ)] := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x i => ?_⟩
    obtain ⟨g,hg,sub,all⟩ := hb x
    obtain ⟨e,he,rfl⟩ := mem_join.mp hg
    have emb : e i ⊆ univ.biUnion e := fun d hd => mem_biUnion.mpr ⟨i,mem_univ _,hd⟩
    exact ⟨e i,he i,emb.trans sub,fun d hd => all d (emb hd)⟩
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x => ?_⟩
    choose e he sub all using hb x
    refine ⟨univ.biUnion e,mem_join.mpr ⟨e,he,rfl⟩,
      biUnion_subset_iff_forall_subset.mpr (fun i _ => sub i),fun d hd => ?_⟩
    obtain ⟨i,_,de⟩ := mem_biUnion.mp hd
    exact all i d de

/-- Active footprint of a family of edges. -/
def footprint (w : ℕ → ℕ) (r : ℕ) (F : Graph) : Edge :=
  (F.biUnion id).filter (fun d => r ∣ w d)
theorem mem_footprint {d : ℕ} :
    d ∈ footprint w r F ↔ (∃ e ∈ F, d ∈ e) ∧ r ∣ w d := by
  simp only [footprint,mem_filter,mem_biUnion,id_eq]

/-- Cells form an unordered partition of the active footprint into p parts. -/
def IsPack (p : ℕ) (D : Edge) (P : Graph) : Prop :=
  P.card = p ∧ (∀ C ∈ P, C ⊆ D ∧ C.Nonempty) ∧
    (∀ C ∈ P, ∀ E ∈ P, ∀ d ∈ C, d ∈ E → C = E) ∧
    ∀ d ∈ D, ∃ C ∈ P, d ∈ C

instance (p : ℕ) (D : Edge) (P : Graph) : Decidable (IsPack p D P) := by
  unfold IsPack; infer_instance

/-- Each nonempty cell has an anchor. Only the remaining labels need
choices. -/
abbrev Paint (D A : Edge) := ↥(D \ A) → ↥A

def cell {A : Edge} (f : Paint D A) (a : ↥A) : Edge :=
  insert a.val (((D \ A).attach.filter (fun d => f d = a)).image Subtype.val)

def patterns (p : ℕ) (D : Edge) : Finset Graph :=
  (D.powersetCard p).biUnion fun A =>
    (univ : Finset (Paint D A)).image fun f => univ.image (cell f)

def packs (p : ℕ) (D : Edge) : Finset Graph :=
  (patterns p D).filter (IsPack p D)

private theorem repack {P : Graph} (h : IsPack p D P) : P ∈ patterns p D := by
  classical
  choose g hg using fun C : ↥P => (h.2.1 C.val C.property).2
  have same (i j : ↥P) (d : ℕ) (hi : d ∈ i.val) (hj : d ∈ j.val) : i = j :=
    Subtype.ext (h.2.2.1 _ i.property _ j.property _ hi hj)
  have inj : Function.Injective g := fun i j eq =>
    same i j (g i) (hg i) (eq.symm ▸ hg j)
  let A := univ.image g
  have sub : A ⊆ D := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (h.2.1 _ i.property).1 (hg i)
  have size : A.card = p := by
    rw [show A = univ.image g from rfl,card_image_of_injective _ inj,card_univ,
      Fintype.card_coe,h.1]
  let rep (i : ↥P) : ↥A := ⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have onto : Function.Surjective rep := by
    intro a
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    exact ⟨i,Subtype.ext hi⟩
  have assign (d : ↥(D \ A)) : ∃ i : ↥P, d.val ∈ i.val := by
    obtain ⟨C,hc,mem⟩ := h.2.2.2 _ (mem_sdiff.mp d.property).1
    exact ⟨⟨C,hc⟩,mem⟩
  choose owner hm using assign
  let f : Paint D A := fun d => rep (owner d)
  have link (d : ↥(D \ A)) (i : ↥P) : f d = rep i ↔ d.val ∈ i.val := by
    constructor
    · intro eq
      have eq' : owner d = i := inj (congrArg Subtype.val eq)
      exact eq' ▸ hm d
    · intro hi
      exact congrArg rep (same (owner d) i d.val (hm d) hi)
  have recover (i : ↥P) : cell f (rep i) = i.val := by
    ext d
    constructor
    · intro hd
      rcases mem_insert.mp hd with eq|mem
      · exact eq ▸ hg i
      obtain ⟨d',hd',rfl⟩ := mem_image.mp mem
      exact (link d' i).mp (mem_filter.mp hd').2
    · intro hi
      by_cases isrep : d = g i
      · exact mem_insert.mpr (.inl isrep)
      have no : d ∉ A := by
        intro hd
        obtain ⟨j,_,eq⟩ := mem_image.mp hd
        have ji := same j i d (eq ▸ hg j) hi
        exact isrep (eq.symm.trans (congrArg g ji))
      let d' : ↥(D \ A) := ⟨d,mem_sdiff.mpr ⟨(h.2.1 _ i.property).1 hi,no⟩⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨d',mem_filter.mpr
        ⟨mem_attach _ _,(link d' i).mpr hi⟩,rfl⟩)
  refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨sub,size⟩,
    mem_image.mpr ⟨f,mem_univ _,?_⟩⟩
  ext C
  constructor
  · intro hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    obtain ⟨i,rfl⟩ := onto a
    exact (recover i).symm ▸ i.property
  · intro hc
    let i : ↥P := ⟨C,hc⟩
    exact mem_image.mpr ⟨rep i,mem_univ _,recover i⟩

theorem mem_packs {P : Graph} : P ∈ packs p D ↔ IsPack p D P := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨repack h,h⟩⟩

/-- A digit with p+t incident labels needs at most choose(p+t,t)p^t
candidate packs before taking the image. This counts patterns, not the
work to combine edges, the number of profiles in later steps or runtime. -/
theorem pack_bound (p : ℕ) (D : Edge) :
    (packs p D).card ≤ D.card.choose p * p^(D.card-p) := by
  apply (card_filter_le _ _).trans
  unfold patterns
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _A ∈ D.powersetCard p, p^(D.card-p) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨sub,size⟩ := mem_powersetCard.mp ha
      apply card_image_le.trans
      rw [card_univ]
      change Fintype.card (↥(D \ A) → ↥A) ≤ _
      simp only [Fintype.card_fun,Fintype.card_coe,card_sdiff_of_subset sub,size]
      exact le_rfl
    _ = _ := by rw [sum_const,card_powersetCard,smul_eq_mul]

theorem deficient {p : ℕ} {D : Edge} (lt : D.card < p) : packs p D = ∅ := by
  apply card_eq_zero.mp
  have h := pack_bound p D
  rw [Nat.choose_eq_zero_of_lt lt,zero_mul] at h
  exact Nat.eq_zero_of_le_zero h

theorem tight (D : Edge) : (packs D.card D).card ≤ 1 := by
  simpa using pack_bound D.card D

def block (w : ℕ → ℕ) (r : ℕ) (F : Graph) (C : Edge) : Graph :=
  F.filter fun e => ∀ d ∈ e, r ∣ w d → d ∈ C


/-- Factor out every edge that can be used on all branches. This removes
a factor as large as |F|^p in the Cartesian product when only a few labels
are active. -/
def merge (w : ℕ → ℕ) (r : ℕ) (F P : Graph) : Graph :=
  let E := block w r F ∅
  core (E ∪ join fun C : ↥P => block w r F C.val \ E)

private theorem merge_iff {v : ℕ → ℕ} {P : Graph} :
    realizable v (merge w r F P) S ↔
      realizable v (join fun C : ↥P => block w r F C.val) S := by
  unfold merge
  rw [core_iff,join_iff]
  let E := block w r F ∅
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x C => ?_⟩
    obtain ⟨e,he,sub,all⟩ := hb x
    rcases mem_union.mp he with same|joined
    · obtain ⟨fe,none⟩ := mem_filter.mp same
      exact ⟨e,mem_filter.mpr ⟨fe,fun d hd dv =>
        (notMem_empty d (none d hd dv)).elim⟩,sub,all⟩
    obtain ⟨f,hf,rfl⟩ := mem_join.mp joined
    have emb : f C ⊆ univ.biUnion f := fun d hd => mem_biUnion.mpr ⟨C,mem_univ _,hd⟩
    exact ⟨f C,(mem_sdiff.mp (hf C)).1,emb.trans sub,fun d hd => all d (emb hd)⟩
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x => ?_⟩
    choose e he sub all using hb x
    by_cases common : ∃ C, e C ∈ E
    · obtain ⟨C,hC⟩ := common
      exact ⟨e C,mem_union.mpr (.inl hC),sub C,all C⟩
    refine ⟨univ.biUnion e,mem_union.mpr (.inr (mem_join.mpr
      ⟨e,fun C => mem_sdiff.mpr ⟨he C,fun hC => common ⟨C,hC⟩⟩,rfl⟩)),
      biUnion_subset_iff_forall_subset.mpr (fun i _ => sub i),fun d hd => ?_⟩
    obtain ⟨i,_,de⟩ := mem_biUnion.mp hd
    exact all i d de


/-- If there is a partition, every inactive edge occurs in each of its
branches. The inactive alternative is needed only in the deficient case. -/
def branches (w : ℕ → ℕ) (p r : ℕ) (F : Graph) : Finset Graph :=
  let U := packs p (footprint w r F)
  if U.Nonempty then U.image (merge w r F) else {block w r F ∅}

private theorem active_branch {P : Graph} (h : IsPack p (footprint w r F) P) :
    merge w r F P ∈ branches w p r F := by
  have mem := mem_packs.mpr h
  simp only [branches,if_pos (show (packs p (footprint w r F)).Nonempty from ⟨P,mem⟩)]
  exact mem_image.mpr ⟨P,mem,rfl⟩

private theorem quiet_branch {v : ℕ → ℕ} (p : ℕ) (h : realizable v (block w r F ∅) S) :
    ∃ G ∈ branches w p r F, realizable v G S := by
  by_cases hP : (packs p (footprint w r F)).Nonempty
  · obtain ⟨P,hP⟩ := hP
    refine ⟨_,active_branch (mem_packs.mp hP),merge_iff.mpr (join_iff.mpr ?_)⟩
    obtain ⟨b,hb⟩ := h
    refine ⟨b,fun x _ => ?_⟩
    obtain ⟨e,he,sub,all⟩ := hb x
    obtain ⟨fe,none⟩ := mem_filter.mp he
    exact ⟨e,mem_filter.mpr ⟨fe,fun d hd dv =>
      (notMem_empty d (none d hd dv)).elim⟩,sub,all⟩
  · exact ⟨_,by simp only [branches,if_neg hP,mem_singleton],h⟩

private theorem complete (hp : 0 < p) (V : Fin p → Edge)
    (sub : ∀ i, V i ⊆ D) (full : ∀ i, (V i).Nonempty)
    (dis : ∀ i j d, d ∈ V i → d ∈ V j → i = j) :
    ∃ A : Fin p → Edge, (∀ i, V i ⊆ A i) ∧ IsPack p D (univ.image A) := by
  classical
  let owner (d : ℕ) : Fin p := if h : ∃ i, d ∈ V i then h.choose else ⟨0,hp⟩
  let A (i : Fin p) := D.filter (fun d => owner d = i)
  have keep (i) : V i ⊆ A i := by
    intro d hd
    have h : ∃ j, d ∈ V j := ⟨i,hd⟩
    refine mem_filter.mpr ⟨sub i hd,?_⟩
    simp only [owner,dif_pos h]
    exact dis _ _ d h.choose_spec hd
  have sep (i j) (d) (hi : d ∈ A i) (hj : d ∈ A j) : i = j :=
    (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have inj : Function.Injective A := by
    intro i j hij
    obtain ⟨d,hd⟩ := full i
    exact sep i j d (keep i hd) (hij ▸ keep i hd)
  refine ⟨A,keep,by simp only [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_,?_,?_⟩
  · intro C hC
    obtain ⟨i,_,rfl⟩ := mem_image.mp hC
    exact ⟨filter_subset _ _,(full i).mono (keep i)⟩
  · intro C hC E hE d u v
    obtain ⟨i,_,rfl⟩ := mem_image.mp hC
    obtain ⟨j,_,rfl⟩ := mem_image.mp hE
    exact congrArg A (sep i j d u v)
  · intro d hd
    exact ⟨A (owner d),mem_image.mpr ⟨owner d,mem_univ _,rfl⟩,mem_filter.mpr ⟨hd,rfl⟩⟩

theorem branches_iff {v : ℕ → ℕ} (hp : 0 < p) :
    (∃ G ∈ step w p r F, realizable v G S) ↔
    ∃ G ∈ branches w p r F, realizable v G S := by
  constructor
  · rintro ⟨G,hg,cover⟩
    obtain ⟨B,hB,sep,rfl⟩ := mem_step.mp hg
    obtain ⟨b,hb⟩ := join_iff.mp (core_iff.mp cover)
    let V := fun i => footprint w r (B i)
    by_cases full : ∀ i, (V i).Nonempty
    · have dis (i j) (d : ℕ) (u : d ∈ V i) (v : d ∈ V j) : i = j := by
        obtain ⟨⟨e,he,de⟩,key⟩ := mem_footprint.mp u
        obtain ⟨⟨f,hf,df⟩,_⟩ := mem_footprint.mp v
        exact sep i j e he f hf d de df key
      have sub (i) : V i ⊆ footprint w r F := by
        intro d hd
        obtain ⟨⟨e,he,de⟩,key⟩ := mem_footprint.mp hd
        exact mem_footprint.mpr ⟨⟨e,hB i he,de⟩,key⟩
      obtain ⟨A,keep,pack⟩ := complete hp V sub full dis
      refine ⟨_,active_branch pack,merge_iff.mpr (join_iff.mpr ⟨b,fun x C => ?_⟩)⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp C.property
      obtain ⟨e,he,sub,all⟩ := hb x i
      refine ⟨e,mem_filter.mpr ⟨hB i he,fun d hd key => ?_⟩,sub,all⟩
      rw [← hi]
      exact keep i (mem_footprint.mpr ⟨⟨e,he,hd⟩,key⟩)
    · push Not at full
      obtain ⟨i,hi⟩ := full
      refine quiet_branch p ⟨b,fun x => ?_⟩
      obtain ⟨e,he,sub,all⟩ := hb x i
      refine ⟨e,mem_filter.mpr ⟨hB i he,fun d hd key => ?_⟩,sub,all⟩
      exact (notMem_empty d (hi ▸ (show d ∈ V i from mem_footprint.mpr ⟨⟨e,he,hd⟩,key⟩))).elim
  · rintro ⟨G,hg,cover⟩
    have opts : G = block w r F ∅ ∨ G ∈ (packs p (footprint w r F)).image (merge w r F) := by
      simp only [branches] at hg
      split at hg
      · exact .inr hg
      · exact .inl (mem_singleton.mp hg)
    rcases opts with rfl|hg
    · let B := fun _ : Fin p => block w r F ∅
      have sep : separated w r B := by
        intro i j e he f hf d de df key
        exact (notMem_empty _ ((mem_filter.mp he).2 d de key)).elim
      obtain ⟨b,hb⟩ := cover
      exact ⟨core (join B),mem_step.mpr ⟨B,fun _ => filter_subset _ _,sep,rfl⟩,
        core_iff.mpr (join_iff.mpr ⟨b,fun x _ => hb x⟩)⟩
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp hg
      have pack := mem_packs.mp hP
      let f : Fin p ≃ ↥P := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,pack.1])
      let B := fun i => block w r F (f i).val
      have sep : separated w r B := by
        intro i j e he g hg d de dg key
        exact f.injective (Subtype.ext (pack.2.2.1 _ (f i).property _ (f j).property d
          ((mem_filter.mp he).2 d de key) ((mem_filter.mp hg).2 d dg key)))
      obtain ⟨b,hb⟩ := join_iff.mp (merge_iff.mp cover)
      exact ⟨core (join B),mem_step.mpr ⟨B,fun _ => filter_subset _ _,sep,rfl⟩,
        core_iff.mpr (join_iff.mpr ⟨b,fun x i => hb x (f i)⟩)⟩


/-- Exact local branching guarantees. The number of child profiles is
at least one and at most choose(m,p) p^(m-p) for m ≥ p. -/
theorem branch_bound (w : ℕ → ℕ) (p r : ℕ) (F : Graph) :
    let m := (footprint w r F).card
    1 ≤ (branches w p r F).card ∧
      (branches w p r F).card ≤ max 1 (m.choose p * p^(m-p)) := by
  simp only [branches]
  split
  · rename_i hp
    exact ⟨Nat.succ_le_of_lt (card_pos.mpr (hp.image _)),
      card_image_le.trans ((pack_bound _ _).trans (le_max_right _ _))⟩
  · simp

theorem deterministic (h : (footprint w r F).card ≤ p) :
    (branches w p r F).card = 1 := by
  obtain ⟨lo,hi⟩ := branch_bound w p r F
  rcases h.eq_or_lt with eq|lt
  · rw [eq] at hi
    exact Nat.le_antisymm (by simpa using hi) lo
  · rw [Nat.choose_eq_zero_of_lt lt] at hi
    exact Nat.le_antisymm (by simpa using hi) lo

end Packing


section Sweep

/-- Prime-power digits of a specific radius. The set is empty if n is
not a prime power. -/
def digits (n : ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun t => t.1.Prime ∧ t.1^(t.2+1) = n

private theorem mem_digits {n p a : ℕ} :
    (p,a) ∈ digits n ↔ p.Prime ∧ p^(a+1) = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  obtain ⟨hp,rfl⟩ := h
  have : p ≤ p^(a+1) := Nat.le_self_pow (by omega) _
  have := Nat.lt_pow_self (n:=a+1) hp.one_lt
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    hp,rfl⟩

/-- Sweep down the radii and combine all final support antichains.
A union over alternative profiles is taken only after they are fully
processed, so incompatible choices on a given digit cannot mix. -/
def sweep : ℕ → (ℕ → ℕ) → Graph → Graph
  | 0, _, F => F
  | n+1, w, F =>
    if (digits (n+1)).Nonempty then
      core ((digits (n+1)).biUnion fun t =>
        (branches w t.1 (n+1) F).biUnion fun G =>
          sweep n (drop w t.1 (n+1)) G)
    else sweep n w F

def within (n : ℕ) (w : ℕ → ℕ) (S : Edge) : Prop :=
  ∀ d ∈ S, 0 < w d ∧ ∀ q : ℕ, q.Prime → ∀ b : ℕ, q^(b+1) ∣ w d → q^(b+1) ≤ n

variable {w : ℕ → ℕ} {S : Edge} {F : Graph} {n p a : ℕ}

private theorem top_digit (h : within (n+1) w S) (hp : p.Prime) (rad : p^(a+1) = n+1) :
    ∀ d ∈ S, ¬p^(a+1)*p ∣ w d := by
  intro d hd bad
  rw [← pow_succ] at bad
  have upper := (h d hd).2 p hp (a+1) bad
  have large := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self (a+1))
  exact (not_le.mpr large) (upper.trans rad.ge)

private theorem within_drop (h : within (n+1) w S) (hp : p.Prime) (rad : p^(a+1) = n+1) :
    within n (drop w p (p^(a+1))) S := by
  intro d hd
  have div := drop_dvd w hp a d
  refine ⟨Nat.pos_of_dvd_of_pos div (h d hd).1,fun q hq b qb => ?_⟩
  have le := (h d hd).2 q hq b (dvd_trans qb div)
  by_contra! ge
  rw [show q^(b+1) = p^(a+1) by omega] at qb
  exact drop_avoids hp (top_digit h hp rad d hd) qb

theorem reduce_min {F : Graph} :
    (∃ e ∈ core F, e ⊆ S) ↔ ∃ e ∈ F, e ⊆ S := by
  constructor
  · rintro ⟨e,he,sub⟩
    exact ⟨e,(mem_core.mp he).1,sub⟩
  · rintro ⟨e,he,sub⟩
    obtain ⟨f,hf,fs⟩ := shrink he
    exact ⟨f,hf,fs.trans sub⟩

theorem sweep_iff (h : within n w S) :
    (∃ e ∈ sweep n w F, e ⊆ S) ↔ realizable w F S := by
  induction n generalizing w F with
  | zero =>
    rw [sweep]
    constructor
    · rintro ⟨e,he,sub⟩
      refine ⟨fun _ => 0,fun x => ⟨e,he,sub,fun d hd => ?_⟩⟩
      have one : w d = 1 := by
        by_contra ne
        obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd ne
        have le := (h d (sub hd)).2 q hq 0 (by simpa using dv)
        simp only [zero_add,pow_one] at le
        exact hq.pos.not_ge le
      simp [one,Int.ModEq]
    · rintro ⟨b,hb⟩
      obtain ⟨e,he,sub,_⟩ := hb 0
      exact ⟨e,he,sub⟩
  | succ n ih =>
    rw [sweep]
    split
    · rename_i active
      rw [reduce_min]
      constructor
      · rintro ⟨e,he,sub⟩
        obtain ⟨⟨p,a⟩,hp,mem⟩ := mem_biUnion.mp he
        obtain ⟨prime,rad⟩ := mem_digits.mp hp
        obtain ⟨G,hg,g⟩ := mem_biUnion.mp mem
        apply (step_iff prime (top_digit h prime rad)).mpr
        apply (branches_iff prime.pos).mpr
        refine ⟨G,?_,(ih (within_drop h prime rad)).mp ⟨e,?_,sub⟩⟩
        · rw [rad]
          exact hg
        · rw [rad]
          exact g
      · intro yes
        obtain ⟨⟨p,a⟩,hp⟩ := active
        obtain ⟨prime,rad⟩ := mem_digits.mp hp
        obtain ⟨G,hg,real⟩ := (branches_iff prime.pos).mp ((step_iff prime (top_digit h prime rad)).mp yes)
        obtain ⟨e,he,sub⟩ := (ih (within_drop h prime rad)).mpr real
        rw [rad] at hg he
        exact ⟨e,mem_biUnion.mpr ⟨(p,a),hp,mem_biUnion.mpr ⟨G,hg,he⟩⟩,sub⟩
    · rename_i none
      apply ih
      intro d hd
      refine ⟨(h d hd).1,fun p hp a dv => ?_⟩
      have le := (h d hd).2 p hp a dv
      by_contra! large
      exact none ⟨(p,a),mem_digits.mpr ⟨hp,by omega⟩⟩

end Sweep


section Local

/-! A supplementary necessary condition for a column with p+t incident
moduli. Every repeated color has a private obstruction, yielding a
prime power missing from all singleton colors. -/

variable {p a : ℕ} {A S : Edge} {c : ℕ → Fin p}

private def repeated (A : Edge) (c : ℕ → Fin p) : Edge :=
  A.filter (fun d => ∃ e ∈ A, e ≠ d ∧ c e = c d)

private theorem excess_size (onto : ∀ i, ∃ d ∈ A, c d = i) :
    p ≤ A.card ∧ (repeated A c).card ≤ 2*(A.card-p) ∧
    (p < A.card → A.card-p < (repeated A c).card) := by
  choose f hf cf using onto
  have inj : Function.Injective f := fun i j eq => (cf i).symm.trans ((congrArg c eq).trans (cf j))
  let R := univ.image f
  let Y := A \ R
  have size : R.card = p := by
    rw [show R = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have sub : R ⊆ A := image_subset_iff.mpr (fun i _ => hf i)
  have cnt : Y.card + p = A.card := by
    simpa only [size] using card_sdiff_add_card_eq_card sub
  have other (e) (he : e ∈ Y) : f (c e) ≠ e := fun eq =>
    (mem_sdiff.mp he).2 (mem_image.mpr ⟨c e,mem_univ _,eq⟩)
  have small : Y ⊆ repeated A c := fun d hd => mem_filter.mpr
    ⟨(mem_sdiff.mp hd).1,f (c d),hf _,other d hd,cf _⟩
  have bound : repeated A c ⊆ Y ∪ Y.image (fun d => f (c d)) := by
    intro d hd
    obtain ⟨da,e,ea,ne,same⟩ := mem_filter.mp hd
    by_cases dr : d ∈ R
    · obtain ⟨i,_,rfl⟩ := mem_image.mp dr
      have eq := same.trans (cf i)
      have no : e ∉ R := by
        intro er
        obtain ⟨j,_,rfl⟩ := mem_image.mp er
        exact ne (congrArg f ((cf j).symm.trans eq))
      exact mem_union.mpr (.inr (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨ea,no⟩,congrArg f eq⟩))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨da,dr⟩))
  have hi := (card_le_card bound).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le Y.card))
  refine ⟨by omega,by omega,fun surplus => ?_⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < Y.card by omega)
  have rep : f (c e) ∈ repeated A c := mem_filter.mpr
    ⟨hf _,e,(mem_sdiff.mp he).1,(other _ he).symm,(cf _).symm⟩
  have grow := card_lt_card ((ssubset_iff_of_subset small).mpr
    ⟨f (c e),rep,notMem_sdiff_of_mem_right (mem_image.mpr ⟨c e,mem_univ _,rfl⟩)⟩)
  omega

def column (S : Edge) (p a : ℕ) := S.filter fun d => p^(a+1) ∣ d

/-- For a top column A of radix p and positive surplus t=|A|-p,
there must be t+1 to 2t exceptional labels. Every exceptional label
possesses a prime power missed by every nonexceptional label in A. -/
theorem surplus_guard (irr : Irred S) (hp : p.Prime)
    (top : ∀ d ∈ S, ¬p^(a+1)*p ∣ d) (nonempty : (column S p a).Nonempty) :
    let A := column S p a
    p ≤ A.card ∧ ∃ X ⊆ A, X.card ≤ 2*(A.card-p) ∧
      (p < A.card → A.card-p < X.card) ∧
      ∀ d ∈ X, ∃ q b : ℕ, q.Prime ∧ q^b ∣ d ∧ ∀ g ∈ A \ X, ¬q^b ∣ g := by
  let A := column S p a
  obtain ⟨b,cover⟩ := irr.2.1
  let color (d : ℕ) := digit hp a (b d)
  let v := drop id p (p^(a+1))
  have high : ∀ d ∈ S, ¬p^(a+1)*p ∣ id d := top
  have priv (d) (hd : d ∈ A) :
      ∃ z : ℤ, z ≡ b d [ZMOD (d:ℤ)] ∧
        ∀ e ∈ S, z ≡ b e [ZMOD (e:ℤ)] → e = d := by
    have nc := (deletion S).mp irr.2.2 d (mem_filter.mp hd).1
    have miss : ∃ z : ℤ, ∀ e ∈ S, z ≡ b e [ZMOD (e:ℤ)] → e = d := by
      by_contra! h
      apply nc
      refine ⟨b,fun z => ?_⟩
      obtain ⟨e,he,hit,ne⟩ := h z
      exact ⟨e,mem_erase.mpr ⟨ne,he⟩,hit⟩
    obtain ⟨z,hz⟩ := miss
    obtain ⟨e,he,hit⟩ := cover z
    exact ⟨z,(hz e he hit) ▸ hit,hz⟩
  have row (d) (hd : d ∈ A) (z : ℤ)
      (hz : ∀ e ∈ S, z ≡ b e [ZMOD (e:ℤ)] → e = d) (i : Fin p) :
      ∃ f ∈ A, color f = i ∧ z ≡ b f [ZMOD (v f:ℤ)] := by
    obtain ⟨y,hy,eq⟩ := lift_joint hp high z i
    obtain ⟨f,hf,hit⟩ := cover y
    obtain ⟨proj,act⟩ := (split_hit hp (high _ hf)).mp hit
    have match' := (eq f hf).trans proj
    have key : p^(a+1) ∣ id f := by
      by_contra no
      have nfd : ¬p^(a+1) ∣ f := no
      have fd := hz f hf (by simpa only [drop,if_neg nfd,id_eq] using match')
      exact no (fd.symm ▸ (mem_filter.mp hd).2)
    exact ⟨f,mem_filter.mpr ⟨hf,key⟩,(act key).symm.trans hy,match'⟩
  have onto (i : Fin p) : ∃ d ∈ A, color d = i := by
    obtain ⟨d,hd⟩ := nonempty
    obtain ⟨z,_,hz⟩ := priv d hd
    obtain ⟨f,hf,col,_⟩ := row d hd z hz i
    exact ⟨f,hf,col⟩
  let X := repeated A color
  obtain ⟨lo,hi,excess⟩ := excess_size onto
  have pin (g) (hg : g ∈ A \ X) (d) (hd : d ∈ A) (z : ℤ)
      (hz : ∀ e ∈ S, z ≡ b e [ZMOD (e:ℤ)] → e = d) :
      z ≡ b g [ZMOD (v g:ℤ)] := by
    obtain ⟨f,hf,col,hit⟩ := row d hd z hz (color g)
    have fg : f = g := by
      by_contra ne
      obtain ⟨ga,out⟩ := mem_sdiff.mp hg
      exact out (mem_filter.mpr ⟨ga,f,hf,ne,col⟩)
    exact fg ▸ hit
  refine ⟨lo,X,filter_subset _ _,hi,excess,fun d hd => ?_⟩
  obtain ⟨da,e,ea,ne,same⟩ := mem_filter.mp hd
  obtain ⟨x,dx,hx⟩ := priv d da
  obtain ⟨y,ey,hy⟩ := priv e ea
  have dis : ¬d ∣ (y-x).natAbs := by
    intro dv
    have xy : x ≡ y [ZMOD (d:ℤ)] := Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr dv)
    exact ne (hy d (mem_filter.mp da).1 (xy.symm.trans dx)).symm
  have eq : digit hp a x = digit hp a y := by
    have c1 := ((split_hit hp (high d (mem_filter.mp da).1)).mp dx).2 (mem_filter.mp da).2
    have c2 := ((split_hit hp (high e (mem_filter.mp ea).1)).mp ey).2 (mem_filter.mp ea).2
    exact c1.trans (same.symm.trans c2.symm)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at dis
  push Not at dis
  obtain ⟨q,t,hq,qd,no⟩ := dis
  refine ⟨q,t,hq,qd,fun g hg gd => ?_⟩
  have gs := (mem_filter.mp (mem_sdiff.mp hg).1).1
  have xy : x ≡ y [ZMOD (g:ℤ)] := (split_hit hp (high g gs)).mpr
    ⟨(pin g hg d da x hx).trans (pin g hg e ea y hy).symm,fun _ => eq⟩
  exact no (dvd_trans gd (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp xy)))


/-- Labels carrying some prime power of frequency at most u in M. -/
noncomputable def scarce (M : Edge) (u : ℕ) : Edge := by
  classical
  exact M.filter fun d => ∃ q b : ℕ, q.Prime ∧ q^b ∣ d ∧
    (M.filter fun g => q^b ∣ g).card ≤ u

/-- If a pool column M loses h labels and the survivors have positive
surplus t over p, then more than t pool labels must carry a prime power
occurring in at most 2t+h members of M. This is a pool-only obstruction
once the proposed deletion count is fixed. -/
theorem scarce_bound (irr : Irred S) (hp : p.Prime)
    (top : ∀ d ∈ S, ¬p^(a+1)*p ∣ d) {M : Edge} (sub : column S p a ⊆ M)
    {h t : ℕ} (deleted : M.card = (column S p a).card + h)
    (size : (column S p a).card = p+t) (pos : 0 < t) :
    t < (scarce M (2*t+h)).card := by
  classical
  let A := column S p a
  have large : p < A.card := by unfold A; omega
  obtain ⟨_,X,xa,hi,lo,key⟩ :=
    surplus_guard irr hp top (card_pos.mp (hp.pos.trans large))
  have ex : X ⊆ scarce M (2*t+h) := by
    intro d hd
    obtain ⟨q,b,hq,qd,miss⟩ := key d hd
    refine mem_filter.mpr ⟨sub (xa hd),q,b,hq,qd,?_⟩
    have small : (M.filter fun g => q^b ∣ g) ⊆ X ∪ (M \ A) := by
      intro g hg
      obtain ⟨gm,qg⟩ := mem_filter.mp hg
      by_cases ga : g ∈ A
      · exact mem_union.mpr (.inl (Classical.byContradiction (fun no => miss g (mem_sdiff.mpr ⟨ga,no⟩) qg)))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨gm,ga⟩))
    apply (card_le_card small).trans
    apply (card_union_le _ _).trans
    rw [show A = column S p a from rfl,card_sdiff_of_subset sub]
    omega
  have lower := lo large
  exact lt_of_lt_of_le (by omega) (card_le_card ex)

#print axioms surplus_guard
#print axioms scarce_bound
end Local



section Result

def singles (U : Edge) : Graph := U.image (fun d => {d})

theorem singles_iff {S U : Edge} (sub : S ⊆ U) :
    realizable id (singles U) S ↔ Covers S := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x => ?_⟩
    obtain ⟨e,he,es,all⟩ := hb x
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    exact ⟨d,es (mem_singleton_self _),all d (mem_singleton_self _)⟩
  · rintro ⟨b,hb⟩
    refine ⟨b,fun x => ?_⟩
    obtain ⟨d,hd,hx⟩ := hb x
    refine ⟨{d},mem_image.mpr ⟨d,sub hd,rfl⟩,singleton_subset_iff.mpr hd,?_⟩
    simpa using hx


/-- Arithmetic prime-power pool, with the full interval for small x.
No period or residue enumeration is required. -/
def labels (x : ℕ) : Edge :=
  if 12 ≤ x then SharpPool.fast x else SharpPool.source x

private theorem label_range {x d : ℕ} (hd : d ∈ labels x) : 1 < d ∧ d ≤ x := by
  apply SharpPool.mem_source.mp
  unfold labels at hd
  split at hd
  · exact (mem_filter.mp hd).1
  · exact hd

theorem label_bound {S : Edge} {x : ℕ} (irr : Irred S) :
    S ⊆ labels x ↔ S.sup id ≤ x := by
  constructor
  · intro sub
    exact Finset.sup_le_iff.mpr (fun _ hd => (label_range (sub hd)).2)
  · intro le
    unfold labels
    split
    · rename_i big
      rw [← SharpPool.pool_formula big]
      exact (pool_spec irr).mpr le
    · exact fun d hd => SharpPool.mem_source.mpr ⟨irr.1 d hd,Finset.sup_le_iff.mp le d hd⟩

def raw (x : ℕ) : Graph :=
  (sweep x id (singles (labels x))).filter (· ⊆ labels x)

/-- Entire antichain of irreducible supports up to a given height. -/
def frontier (x : ℕ) : Graph := core (raw x)

private theorem raw_iff {x : ℕ} {S : Edge} (sub : S ⊆ labels x) :
    (∃ e ∈ raw x, e ⊆ S) ↔ Covers S := by
  have ready : within x id S := by
    intro d hd
    have pos : 0 < d := Nat.lt_trans Nat.zero_lt_one ((label_range (sub hd)).1)
    exact ⟨pos,fun p _ a dv => (Nat.le_of_dvd pos dv).trans (label_range (sub hd)).2⟩
  rw [← singles_iff sub,← sweep_iff ready]
  exact ⟨fun ⟨e,he,es⟩ => ⟨e,(mem_filter.mp he).1,es⟩,
    fun ⟨e,he,es⟩ => ⟨e,mem_filter.mpr ⟨he,es.trans sub⟩,es⟩⟩

private theorem raw_cover {S : Edge} {x : ℕ} (mem : S ∈ raw x) : Covers S :=
  (raw_iff (mem_filter.mp mem).2).mp ⟨S,mem,Subset.refl _⟩

theorem frontier_spec {x : ℕ} {S : Edge} :
    S ∈ frontier x ↔ Irred S ∧ S.sup id ≤ x := by
  constructor
  · intro mem
    obtain ⟨hr,minimal⟩ := mem_core.mp mem
    have sub := (mem_filter.mp hr).2
    have irr : Irred S := by
      refine ⟨fun d hd => (label_range (sub hd)).1,raw_cover hr,fun T lt cov => ?_⟩
      obtain ⟨e,he,et⟩ := (raw_iff (lt.1.trans sub)).mpr cov
      exact lt.2 ((minimal e he (et.trans lt.1)).trans et)
    exact ⟨irr,(label_bound irr).mp sub⟩
  · rintro ⟨irr,hx⟩
    obtain ⟨e,he,sub⟩ := (raw_iff ((label_bound irr).mpr hx)).mpr irr.2.1
    have necessary (f) (hf : f ∈ raw x) (fs : f ⊆ S) : S ⊆ f := by
      by_contra no
      exact irr.2.2 _ ⟨fs,no⟩ (raw_cover hf)
    exact mem_core.mpr ⟨(Subset.antisymm sub (necessary _ he sub)) ▸ he,necessary⟩

/-- Layer of fixed cardinality in the height profile. -/
def layer (k x : ℕ) : Graph := (frontier x).filter fun S => S.card = k

theorem layer_eq (k x : ℕ) : layer k x = familyAt k x := by
  ext S
  rw [layer,mem_filter,frontier_spec,familyAt_spec]
  tauto

/-- The complete fixed-size count as the cardinality of one layer. -/
def tally (k : ℕ) := (layer k (maxValue k)).card

theorem tally_spec (k : ℕ) :
    tally k = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard := by
  rw [tally,layer_eq]
  exact exact_count k

theorem layer_iff {k : ℕ} (hk : 5 ≤ k) (x : ℕ) :
    (layer k x).Nonempty ↔ leastModulus k ≤ x := by
  rw [layer_eq]
  have hl := exact_minimum k hk
  constructor
  · rintro ⟨S,hs⟩
    obtain ⟨hi,hc,b⟩ := familyAt_spec.mp hs
    exact (hl.2 ⟨S,hi,hc,rfl⟩).trans b
  · intro le
    obtain ⟨S,hs,hc,e⟩ := hl.1
    exact ⟨S,familyAt_spec.mpr ⟨hs,hc,e.trans_le le⟩⟩

def present (k x : ℕ) : Bool :=
  if (labels x).card < k then false else decide ((layer k x).Nonempty)

theorem present_iff {k : ℕ} (hk : 5 ≤ k) (x : ℕ) :
    present k x = true ↔ leastModulus k ≤ x := by
  have hl := exact_minimum k hk
  unfold present
  split
  · rename_i small
    simp only [Bool.false_eq_true,false_iff]
    intro le
    obtain ⟨S,irr,card,eq⟩ := hl.1
    exact small.not_ge (card ▸ card_le_card ((label_bound irr).mpr (eq.trans_le le)))
  rw [decide_eq_true_eq,layer_iff hk]

/-- Search first in a linear interval, falling back to the global
exponential cap when the layer test at 4k fails. -/
def upper (k : ℕ) := if present k (4*k) then 4*k else maxValue k
def minimum (k : ℕ) :=
  let u := upper k
  Narrow.bisect (present k) (k+1) u (Nat.log 2 (u-(k+1))+1)

theorem minimum_eq (k : ℕ) (hk : 5 ≤ k) : minimum k = leastModulus k := by
  have ub : leastModulus k ≤ upper k := by
    unfold upper
    split
    · exact (present_iff hk _).mp (by assumption)
    exact (exact_minimum k hk).2 (exact_maximum k hk).1
  exact Narrow.bisect_eq (present_iff hk) (size_lower (exact_minimum k hk).1)
    ub (Nat.lt_pow_succ_log_self (by decide) _)

theorem minimum_spec (k n : ℕ) :
    IsLeast (Largest k) n ↔ 5 ≤ k ∧ n = minimum k := by
  constructor
  · intro hl
    obtain ⟨S,hS,c,_⟩ := hl.1
    have hk := (admissible hS).trans c.le
    exact ⟨hk,(hl.unique (exact_minimum k hk)).trans (minimum_eq k hk).symm⟩
  · rintro ⟨hk,rfl⟩
    rw [minimum_eq _ hk]
    exact exact_minimum k hk

open Filter Topology in
theorem minimum_limit :
    Tendsto (fun k : ℕ => (minimum k : ℝ) / k) atTop (𝓝 (1 / (1 - Real.log 2))) :=
  any_minimum _ (fun k hk => (minimum_spec k _).mpr ⟨hk,rfl⟩)


/-- Height cumulative formula with no minimization or bisection. -/
theorem height_sum (k : ℕ) (hk : 5 ≤ k) :
    minimum k = ∑ x ∈ range (maxValue k), if (layer k x).card = 0 then 1 else 0 := by
  have bound : leastModulus k ≤ maxValue k := (exact_minimum k hk).2 (exact_maximum k hk).1
  have eq : ((range (maxValue k)).filter fun x => (layer k x).card = 0) =
      range (leastModulus k) := by
    ext x
    have spec := layer_iff hk x
    rw [mem_filter,mem_range,mem_range]
    rw [← card_pos] at spec
    omega
  rw [← sum_filter,eq,sum_const,card_range,smul_eq_mul,mul_one,minimum_eq k hk]

end Result

#print axioms pack_bound
#print axioms branch_bound
#print axioms deterministic
#print axioms frontier_spec
#print axioms tally_spec
#print axioms minimum_spec
#print axioms minimum_limit
#print axioms height_sum
end E1189.Hyper
