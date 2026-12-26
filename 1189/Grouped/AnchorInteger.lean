import AnchorBarrier

/-! The finite-product modification theorem for integer irreducibility.
An axis is a prime and a zero-based depth. The allowed axes are partitioned
arbitrarily into two disjoint sets, with no requirement of squarefreeness. -/

noncomputable section
namespace E1189.Barrier
open Finset Expanded
open scoped Classical
open private E1189.Hyper.quotient E1189.Hyper.digit E1189.Hyper.digit_iff
  E1189.Hyper.choose_lift from ShapeFurther
set_option maxHeartbeats 1200000

private theorem prime_digits {p : ℕ} (hp : Nat.Prime p) (x y : ℤ) (e : ℕ) :
    x ≡ y [ZMOD ((p^e : ℕ):ℤ)] ↔
    ∀ j < e, E1189.Hyper.digit hp j x = E1189.Hyper.digit hp j y := by
  induction e with
  | zero => simp [Int.ModEq]
  | succ e ih =>
    rw [pow_succ,E1189.Hyper.quotient (Nat.pow_pos hp.pos),ih,← E1189.Hyper.digit_iff hp]
    constructor
    · rintro ⟨h,g⟩ j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact h j lt
      · exact g
    · exact fun h => ⟨fun j hj => h j (by omega),h _ (Nat.lt_succ_self _)⟩

private theorem all_digits {d : ℕ} {x y : ℤ} :
    x ≡ y [ZMOD (d:ℤ)] ↔ ∀ t : Digit, ∀ h : t.1.Prime, radius t ∣ d →
      E1189.Hyper.digit h t.2 x = E1189.Hyper.digit h t.2 y := by
  constructor
  · intro he t hp hd
    have hh := he.of_dvd (Int.natCast_dvd_natCast.mpr hd)
    exact (prime_digits hp x y (t.2+1)).mp hh _ (Nat.lt_succ_self _)
  intro hf
  rw [Int.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd, prime_digits hp]
  intro j hj
  exact hf (p,j) hp ((pow_dvd_pow p hj).trans hd)

private theorem fill_digits (S : Finset Digit) (v : Digit → ℕ)
    (hp : ∀ t ∈ S, t.1.Prime) (hv : ∀ t ∈ S, v t < t.1) :
    ∃ z : ℤ, ∀ t ∈ S, ∀ h : t.1.Prime, (E1189.Hyper.digit h t.2 z).val = v t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact ⟨0, by simp⟩
    obtain ⟨s,hs,hm⟩ := exists_max_image S Prod.snd hne
    let W := S.erase s
    have sub : W ⊆ S := erase_subset _ _
    obtain ⟨y,hy⟩ := ih W (erase_ssubset hs) (fun _ h => hp _ (sub h))
      (fun _ h => hv _ (sub h))
    let B := s.1^s.2 :: elems (W.image radius)
    have no : ¬radius s ∣ period B := by
      apply power_period (hp s hs)
      intro d hd
      rcases List.mem_cons.mp hd with rfl|ht
      · exact fun he => (Nat.not_succ_le_self _)
          ((Nat.pow_dvd_pow_iff_le_right (hp s hs).one_lt).mp he)
      obtain ⟨t,tw,rfl⟩ := mem_image.mp (mem_elems.mp ht)
      have st (u : Digit) (hu : u ∈ S) : standard (u,0) :=
        ⟨hp _ hu,by change 0 < u.1-1; have := (hp u hu).two_le; omega⟩
      exact divide_radius (st s hs) (st t (sub tw)) (hm t (sub tw)) (mem_erase.mp tw).1
    have lo : s.1^s.2 ∣ period B := dvd_period (List.mem_cons_self ..)
    obtain ⟨z,yz,ok⟩ := E1189.Hyper.choose_lift (hp s hs) lo no y ⟨v s,hv s hs⟩
    refine ⟨z,fun t ht ht' => ?_⟩
    by_cases he : t = s
    · subst t
      exact congrArg Fin.val ok
    have htW : t ∈ W := mem_erase.mpr ⟨he,ht⟩
    have hd : radius t ∣ period B :=
      dvd_period (List.mem_cons.mpr (Or.inr (mem_elems.mpr (mem_image.mpr ⟨t,htW,rfl⟩))))
    have de := all_digits.mp yz t ht' hd
    exact (congrArg Fin.val de.symm).trans (hy t htW ht')

def alphabet (A : Finset Digit) (i : ↥A) := i.val.1
def support (A : Finset Digit) (d : ℕ) : Finset ↥A :=
  univ.filter fun i => radius i.val ∣ d

structure Split (A B : Finset Digit) : Prop where
  left : ∀ t ∈ A, t.1.Prime
  right : ∀ t ∈ B, t.1.Prime
  disjoint : Disjoint A B

variable {A B : Finset Digit} {L : Type}

def read (A : Finset Digit) (h : ∀ t ∈ A, t.1.Prime) (x : ℤ) : Word (alphabet A) :=
  fun i => E1189.Hyper.digit (h _ i.property) i.val.2 x

theorem Split.write (s : Split A B) (a : Word (alphabet A)) (b : Word (alphabet B)) :
    ∃ z : ℤ, read A s.left z = a ∧ read B s.right z = b := by
  let v (t : Digit) :=
    if h : t ∈ A then (a ⟨t,h⟩).val else if h : t ∈ B then (b ⟨t,h⟩).val else 0
  have hpr (t) (ht : t ∈ A ∪ B) : t.1.Prime :=
    (mem_union.mp ht).elim (s.left t) (s.right t)
  have hv (t) (ht : t ∈ A ∪ B) : v t < t.1 := by
    unfold v
    split
    · rename_i h
      exact (a ⟨t,h⟩).isLt
    · rename_i h
      have ht' := (mem_union.mp ht).resolve_left h
      rw [dif_pos ht']
      exact (b ⟨t,ht'⟩).isLt
  obtain ⟨z,hz⟩ := fill_digits (A ∪ B) v hpr hv
  refine ⟨z,?_,?_⟩
  · funext i
    apply Fin.ext
    have he := hz _ (mem_union_left B i.property) (s.left _ i.property)
    simp only [v,dif_pos i.property] at he
    exact he
  · funext i
    apply Fin.ext
    have hd : i.val ∉ A := fun h => disjoint_left.mp s.disjoint h i.property
    have he := hz _ (mem_union_right A i.property) (s.right _ i.property)
    simp only [v,dif_neg hd,dif_pos i.property] at he
    exact he

def Listed (A B : Finset Digit) (d : ℕ) := ∀ t : Digit, t.1.Prime → radius t ∣ d → t ∈ A ∪ B

theorem Split.match_iff (s : Split A B) {d : ℕ} (hd : Listed A B d) (x y : ℤ) :
    x ≡ y [ZMOD (d:ℤ)] ↔
    Match (support A d) (read A s.left y) (read A s.left x) ∧
    Match (support B d) (read B s.right y) (read B s.right x) := by
  rw [all_digits]
  constructor
  · intro h
    exact ⟨fun i hi => h _ (s.left _ i.property) (mem_filter.mp hi).2,
      fun i hi => h _ (s.right _ i.property) (mem_filter.mp hi).2⟩
  rintro ⟨a,b⟩ t hp hv
  rcases mem_union.mp (hd t hp hv) with ha|hb
  · exact a ⟨t,ha⟩ (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · exact b ⟨t,hb⟩ (mem_filter.mpr ⟨mem_univ _,hv⟩)

theorem Split.covers_iff (s : Split A B) (T : Finset L) (m : L → ℕ)
    (hm : ∀ l, Listed A B (m l)) (hi : Function.Injective m) :
    Covers (T.image m) ↔ Possible (alphabet A) (alphabet B) T
      (fun l => support A (m l)) (fun l => support B (m l)) := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨fun l => read A s.left (r (m l)), fun l => read B s.right (r (m l)), fun x y => ?_⟩
    obtain ⟨z,rfl,rfl⟩ := s.write x y
    obtain ⟨d,hd,he⟩ := hr z
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
    obtain ⟨a,b⟩ := (s.match_iff (hm l) _ _).mp he
    exact ⟨l,hl,a,b⟩
  · rintro ⟨a,b,h⟩
    choose r hr using fun l => s.write (a l) (b l)
    refine ⟨Function.extend m r (fun _ => 0), fun x => ?_⟩
    obtain ⟨l,hl,ha,hb⟩ := h (read A s.left x) (read B s.right x)
    refine ⟨m l, mem_image_of_mem _ hl, ?_⟩
    rw [hi.extend_apply, s.match_iff (hm l), (hr l).1, (hr l).2]
    exact ⟨ha,hb⟩

/-- Integer moduli use the same selected digits before and after a change.
Only lower digits in U can differ, and only for multi-axis rows. -/
structure Change (A B : Finset Digit) (S : Finset L) (m n : L → ℕ)
    (U : Finset ↥B) : Prop where
  split : Split A B
  leftListed : ∀ l, Listed A B (m l)
  rightListed : ∀ l, Listed A B (n l)
  leftInj : Function.Injective m
  rightInj : Function.Injective n
  leftValid : ∀ l ∈ S, 1 < m l
  rightValid : ∀ l ∈ S, 1 < n l
  same : ∀ l, support A (n l) = support A (m l)
  fix : ∀ l ∈ S, (support A (m l)).card ≤ 1 → support B (n l) = support B (m l)
  add : ∀ l ∈ S, support B (n l) ⊆ support B (m l) ∪ U
  del : ∀ l ∈ S, support B (m l) ⊆ support B (n l) ∪ U

variable {S : Finset L} {m n : L → ℕ} {U : Finset ↥B} {i : ↥A} {b : ℕ}

/-- Every deletion, of any size, is free to reassign all surviving residues. -/
theorem Change.covers (d : Change A B S m n U)
    (c : Certificate (alphabet A) b S (fun l => support A (m l))
      (fun l => support B (m l)) i U) {T : Finset L} (ht : T ⊆ S) :
    Covers (T.image m) ↔ Covers (T.image n) := by
  rw [d.split.covers_iff _ _ d.leftListed d.leftInj,
    d.split.covers_iff _ _ d.rightListed d.rightInj]
  simp only [d.same]
  refine possible_iff c ht d.fix ?_ ?_
  · intro l hl v hv
    exact (@Finset.mem_union (↥B) (fun a b => Classical.propDecidable (a=b)) _ _ _).mpr
      (mem_union.mp (d.add l hl hv))
  · intro l hl v hv
    exact (@Finset.mem_union (↥B) (fun a b => Classical.propDecidable (a=b)) _ _ _).mpr
      (mem_union.mp (d.del l hl hv))

/-- The finite agreement test implies irreducibility equivalence for the
original integer definition, including all reassignments on proper subsets. -/
theorem Change.irred (d : Change A B S m n U)
    (c : Certificate (alphabet A) b S (fun l => support A (m l))
      (fun l => support B (m l)) i U) :
    Irred (S.image m) ↔ Irred (S.image n) := by
  have vm : Valid (S.image m) := by
    intro e he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact d.leftValid l hl
  have vn : Valid (S.image n) := by
    intro e he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact d.rightValid l hl
  rw [Irred, Irred, and_iff_right vm, and_iff_right vn, deletion, deletion,
    d.covers c (Subset.refl S)]
  apply and_congr_right
  intro _
  simp only [forall_mem_image, ← image_erase d.leftInj, ← image_erase d.rightInj]
  exact forall_congr' fun l => forall_congr' fun _ =>
    not_congr (d.covers c (erase_subset l S))

#print axioms Split.write
#print axioms Split.covers_iff
#print axioms Change.covers
#print axioms Change.irred
end E1189.Barrier
