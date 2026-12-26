import Forcing

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 2400000
variable {N m L s t : ℕ} {S : ℕ → ℕ}
local notation "G" => ZMod N

/-- Natural-number prefix marks on indices 0,...,m with distinct positive differences. -/
structure GoodMarks (S : ℕ → ℕ) (m L : ℕ) : Prop where
  bound : ∀ i ≤ m, S i ≤ L
  rising : ∀ i j, i < j → j ≤ m → S i < S j
  unique : ∀ i j k l, i < j → j ≤ m → k < l → l ≤ m →
    S j - S i = S l - S k → i = k ∧ j = l

def mark (N : ℕ) (S : ℕ → ℕ) (i : ℕ) : ZMod N := S i
def marks (N : ℕ) (S : ℕ → ℕ) (A : Finset ℕ) : Finset (ZMod N) := A.image (mark N S)
def shift (N : ℕ) (S : ℕ → ℕ) (p : ℕ × ℕ) : ZMod N :=
  mark N S p.2 - mark N S p.1
def shifts (N : ℕ) (S : ℕ → ℕ) (P : Finset (ℕ × ℕ)) : Finset (ZMod N) :=
  P.image (shift N S)


lemma recover_nat {a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : G) = (b : G)) :
    a = b := by
  have e := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at e

lemma mark_inj (g : GoodMarks S m L) (large : 4*L < N) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (e : mark N S i = mark N S j) : i = j := by
  have := g.bound i hi
  have := g.bound j hj
  have eq := recover_nat (a:=S i) (b:=S j) (N:=N) (by omega) (by omega) e
  rcases lt_trichotomy i j with a|a|a
  · have := g.rising _ _ a hj
    omega
  · exact a
  · have := g.rising _ _ a hi
    omega

lemma marks_card (g : GoodMarks S m L) (large : 4*L < N)
    {A : Finset ℕ} (hA : ∀ i ∈ A, i ≤ m) : (marks N S A).card = A.card :=
  card_image_iff.mpr (fun i hi j hj => mark_inj g large (hA i hi) (hA j hj))

/-- Equality modulo N of two directed differences determines both ordered endpoints. -/
lemma recover_difference (g : GoodMarks S m L) (large : 4*L < N)
    {i j k l : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) (hl : l ≤ m)
    (neq : i ≠ j) (e : mark N S j - mark N S i = mark N S l - mark N S k) :
    i = k ∧ j = l := by
  have := g.bound i hi
  have := g.bound j hj
  have := g.bound k hk
  have := g.bound l hl
  have ec : ((S j+S k:ℕ) : G) = ((S l+S i:ℕ) : G) := by
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_eq_sub_iff_add_eq_add.mp e
  have ez := recover_nat (by omega) (by omega) ec
  rcases lt_or_gt_of_ne neq with a|a
  · have := g.rising i j a hj
    have b : k < l := by
      rcases lt_trichotomy k l with h|rfl|h
      · exact h
      · omega
      · have := g.rising l k h hk
        omega
    exact g.unique i j k l a hj b hl (by omega)
  · have := g.rising j i a hi
    have b : l < k := by
      rcases lt_trichotomy l k with h|rfl|h
      · exact h
      · omega
      · have := g.rising k l h hl
        omega
    exact (g.unique j i l k a hi b hk (by omega)).symm

theorem marks_thin (g : GoodMarks S m L) (large : 4*L < N)
    {A : Finset ℕ} (hA : ∀ i ∈ A, i ≤ m) : Thin (marks N S A) := by
  intro x hx y hy u hu v hv e ne
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨rfl,rfl⟩ := recover_difference g large (hA i hi) (hA j hj)
    (hA k hk) (hA l hl) (fun h => ne (congrArg (mark N S) h.symm)) e
  exact ⟨rfl,rfl⟩


lemma shift_ne (g : GoodMarks S m L) (large : 4*L < N)
    {p : ℕ × ℕ} (lt : p.1 < p.2) (hi : p.2 ≤ m) : shift N S p ≠ 0 := by
  intro h
  have := mark_inj g large hi (lt.le.trans hi) (sub_eq_zero.mp h)
  omega

lemma shift_inj (g : GoodMarks S m L) (large : 4*L < N)
    {p q : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 ≤ m) (hq : q.1 < q.2 ∧ q.2 ≤ m)
    (e : shift N S p = shift N S q) : p = q := by
  have h := recover_difference g large (hp.1.le.trans hp.2) hp.2
    (hq.1.le.trans hq.2) hq.2 hp.1.ne e
  exact Prod.ext h.1 h.2

lemma shifts_card (g : GoodMarks S m L) (large : 4*L < N)
    {P : Finset (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ m) :
    (shifts N S P).card = P.card :=
  card_image_iff.mpr (fun p hp q hq => shift_inj g large (hP p hp) (hP q hq))

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

/-- An ordered deletion witness records the four indices as ((i,k),(j,l)).
    Removing the terms s+1,...,t makes the two displayed block sums equal. -/
def witnesses (S : ℕ → ℕ) (m s t : ℕ) : Finset Quad :=
  let I := range (m+1) ×ˢ range (m+1)
  (I ×ˢ I).filter fun x => x.1.1 < s ∧ s < t ∧ t < x.1.2 ∧ x.1.2 < x.2.1 ∧
    x.2.1 < x.2.2 ∧
    S x.1.2 - S x.1.1 - (S t - S s) = S x.2.2 - S x.2.1

theorem witnesses_mem {i k j l : ℕ} :
    ((i,k),(j,l)) ∈ witnesses S m s t ↔ i < s ∧ s < t ∧ t < k ∧ k < j ∧
      j < l ∧ l ≤ m ∧ S k - S i - (S t - S s) = S l - S j := by
  simp only [witnesses,mem_filter,mem_product,mem_range]
  omega


lemma lift_hit (g : GoodMarks S m L) (large : 4*L < N)
    {i k j l : ℕ} (a : i < s) (st : s < t) (b : t < k)
    (kj : k < j) (jm : j ≤ m) (lm : l ≤ m)
    (e : mark N S j - mark N S i - (mark N S l - mark N S k) =
      mark N S t - mark N S s) :
    ((i,k),(j,l)) ∈ witnesses S m s t := by
  have := g.bound i (by omega)
  have := g.bound k (by omega)
  have := g.bound j jm
  have := g.bound l lm
  have := g.bound s (by omega)
  have := g.bound t (by omega)
  have eq : ((S j+S k+S s:ℕ):G) = ((S i+S l+S t:ℕ):G) := by
    simp only [Nat.cast_add]
    unfold mark at e
    calc
      _ = ((S j:G) - S i - ((S l:G) - S k)) + ((S i:G)+S l+S s) := by ring
      _ = _ := by rw [e]; ring
  have he := recover_nat (by omega) (by omega) eq
  have := g.rising i s a (by omega)
  have := g.rising s t st (by omega)
  have := g.rising t k b (by omega)
  have jl : j < l := by
    rcases lt_trichotomy j l with h|rfl|h
    · exact h
    · omega
    · have := g.rising l j h jm
      omega
  exact witnesses_mem.mpr ⟨a,st,b,kj,jl,lm,by omega⟩

theorem hits_card (A B C D : Finset G) (d : G) :
    hits A B C D d =
    (((A ×ˢ B) ×ˢ (C ×ˢ D)).filter
      (fun p => p.1.1-p.1.2-(p.2.1-p.2.2)=d)).card := by
  rw [card_filter,sum_product]
  rfl

/-- Every cyclic solution lifts to a genuine ordered deletion collision. -/
theorem hits_le_witnesses (g : GoodMarks S m L) (large : 4*L < N)
    {A B C : Finset ℕ}
    (left : ∀ i ∈ A, i < s) (st : s < t) (right : ∀ k ∈ B, t < k)
    (sep : ∀ k ∈ B, ∀ j ∈ C, k < j) (last : ∀ l ∈ C, l ≤ m) :
    hits (marks N S C) (marks N S A) (marks N S C) (marks N S B)
      (mark N S t - mark N S s) ≤ (witnesses S m s t).card := by
  rw [hits_card]
  apply card_le_card_of_surjOn (fun w : Quad =>
    ((mark N S w.2.1,mark N S w.1.1),(mark N S w.2.2,mark N S w.1.2)))
  rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hw
  obtain ⟨h,e⟩ := mem_filter.mp hw
  simp only [mem_product] at h
  obtain ⟨⟨hx,hy⟩,hu,hv⟩ := h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  exact ⟨((i,k),(j,l)),lift_hit g large (left i hi) st (right k hk)
    (sep k hk j hj) (last j hj) (last l hl) e,rfl⟩


theorem many_witnesses (g : GoodMarks S m L) (large : 4*L < N)
    {A B C : Finset ℕ} {P : Finset (ℕ × ℕ)}
    (ordered : ∀ p ∈ P, p.1 < p.2)
    (left : ∀ p ∈ P, ∀ i ∈ A, i < p.1) (right : ∀ p ∈ P, ∀ k ∈ B, p.2 < k)
    (sep : ∀ k ∈ B, ∀ j ∈ C, k < j) (last : ∀ l ∈ C, l ≤ m)
    {D : ℕ} (h : ∃ d ∈ shifts N S P, D < 8*N*hits (marks N S C)
      (marks N S A) (marks N S C) (marks N S B) d) :
    ∃ p ∈ P, D < 8*N*(witnesses S m p.1 p.2).card := by
  obtain ⟨d,hd,e⟩ := h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact ⟨p,hp,e.trans_le (Nat.mul_le_mul_left _ (hits_le_witnesses g large
    (left p hp) (ordered p hp) (right p hp) sep last))⟩

/-- End-to-end forcing from phase and energy hypotheses on natural mark indices. -/
theorem force_witnesses [NeZero N] (g : GoodMarks S m L) (large : 4*L < N)
    {A B C : Finset ℕ} {P : Finset (ℕ × ℕ)}
    (ordered : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ m)
    (left : ∀ p ∈ P, ∀ i ∈ A, i < p.1) (right : ∀ p ∈ P, ∀ k ∈ B, p.2 < k)
    (sep : ∀ k ∈ B, ∀ j ∈ C, k < j) (last : ∀ l ∈ C, l ≤ m)
    (a : A.card = P.card) (b : B.card = P.card) (tp : 0 < P.card)
    (size : P.card ≤ C.card)
    {x y : ℝ} (hx : x < C.card) (hy : y ≤ x) (yp : 0 ≤ y)
    (gap : mass (marks N S C) y - mass (marks N S C) x ≤ (C.card:ℝ)^2 / 4)
    (small : 16*y*N < (C.card:ℝ)*P.card^2)
    (ph : ∀ p ∈ P,
      (∀ i ∈ A, ∀ r ∈ high (marks N S C) x,
        ‖ZMod.stdAddChar (r*mark N S i)-ZMod.stdAddChar (r*mark N S p.1)‖ ≤ 1/4) ∧
      (∀ k ∈ B, ∀ r ∈ high (marks N S C) x,
        ‖ZMod.stdAddChar (r*mark N S k)-ZMod.stdAddChar (r*mark N S p.2)‖ ≤ 1/4)) :
    ∃ p ∈ P, C.card^2 * P.card^2 < 8*N*(witnesses S m p.1 p.2).card := by
  obtain ⟨p,hp⟩ := card_pos.mp tp
  obtain ⟨j,hj⟩ := card_pos.mp (tp.trans_le size)
  have hA : ∀ i ∈ A, i ≤ m := fun i hi =>
    ((left p hp i hi).trans (ordered p hp).1).le.trans (ordered p hp).2
  have hB : ∀ k ∈ B, k ≤ m := fun k hk =>
    (sep k hk j hj).le.trans (last j hj)
  have cA := marks_card g large hA
  have cB := marks_card g large hB
  have cC := marks_card g large last
  have cP := shifts_card g large ordered
  apply many_witnesses g large (fun q hq => (ordered q hq).1) left right sep last
  rw [← cC,← cP]
  apply force (marks_thin g large hA) (marks_thin g large hB)
    (cA.trans (a.trans cP.symm)) (cB.trans (b.trans cP.symm))
    (by omega) (by omega) (x:=x) (y:=y) (by rwa [cC]) hy yp
    (by rwa [cC]) (by rwa [cC,cP])
  intro d hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  refine ⟨mark N S q.1,mark N S q.2,rfl,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (ph q hq).1 i hi
  · intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact (ph q hq).2 k hk

#print axioms Echo357.marks_thin
#print axioms Echo357.shifts_card
#print axioms Echo357.shift_ne
#print axioms Echo357.hits_le_witnesses
#print axioms Echo357.force_witnesses

end Echo357

