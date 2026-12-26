import Deletion
import ListEntropy
noncomputable section
namespace Echo357
open Finset Count357
open scoped Classical
set_option maxHeartbeats 3600000

variable {m n d : ℕ} {S : ℕ → ℤ}

lemma mn_bound (g : Good n m S) : m ≤ n := (maximal g).trans (by
    have hi := mem_filter.mp ((lengths n).max'_mem (zero_length n))
    exact Nat.le_of_lt_succ (mem_range.mp hi.1))

lemma sizes (g : Good n m S) (i : ℕ) (hi : i ≤ m) : 0 ≤ S i ∧ S i ≤ (i:ℤ)*n := by
  induction i with
  | zero => simp [g.1]
  | succ i ih =>
    have h := ih (by omega)
    have a := g.2.1 i hi
    unfold step at a
    push_cast
    rw [add_mul,one_mul]
    omega

lemma rise (g : Good n m S) (i j : ℕ) (ij : i < j) (jm : j ≤ m) : S i < S j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := (g.2.1 j jm).1
    unfold step at a
    by_cases eq : i = j
    · rw [eq]; omega
    · exact lt_trans (ih (by omega) (by omega)) (by omega)

lemma to_marks (g : Good n m S) : GoodMarks (fun i => (S i).toNat) m (n^2) := by
  constructor
  · intro i hi
    have h := (sizes g i hi).2
    have h' : (i:ℤ)*n ≤ (n:ℤ)^2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.trans (mn_bound g)) (by simp)
    exact Int.toNat_le.mpr (by push_cast; exact h.trans h')
  · intro i j ij jm
    have := (sizes g i (ij.le.trans jm)).1
    have := rise g i j ij jm
    omega
  · intro i j k l ij jm kl lm eq
    have := (sizes g i (ij.le.trans jm)).1
    have := (sizes g k (kl.le.trans lm)).1
    have := rise g i j ij jm
    have := rise g k l kl lm
    exact g.2.2.2 i j k l ij jm kl lm (by omega)

/-- Equality after deleting [s,t) in the zero-based list. -/
def broken (S : ℕ → ℤ) (m s t : ℕ) (x : Quad) : Prop :=
  let ((i,k),(j,l)) := x
  i < s ∧ s < t ∧ t < k ∧ k < j ∧ j < l ∧ l ≤ m ∧
    (∑ r ∈ range (s-i), step S (i+r)) + (∑ r ∈ range (k-t), step S (t+r)) =
      ∑ r ∈ range (l-j), step S (j+r)

lemma actual_blocks (g : Good n m S) {x : Quad} {s t : ℕ}
    (h : x ∈ witnesses (fun i => (S i).toNat) m s t) : broken S m s t x := by
  obtain ⟨⟨i,k⟩,j,l⟩ := x
  obtain ⟨a,b,c,e,f,lm,eq⟩ := witnesses_mem.mp h
  refine ⟨a,b,c,e,f,lm,?_⟩
  rw [block _ _ _ a.le,block _ _ _ c.le,block _ _ _ f.le]
  have lin (v : ℕ) (vm : v ≤ m) : ((S v).toNat : ℤ) = S v :=
    Int.toNat_of_nonneg (sizes g v vm).1
  have jk : (S j).toNat < (S l).toNat := (to_marks g).rising j l f lm
  have ik : (S i).toNat < (S k).toNat := (to_marks g).rising _ _ (by omega) (by omega)
  have st : (S s).toNat < (S t).toNat := (to_marks g).rising _ _ b (by omega)
  have add : (S k).toNat + (S j).toNat + (S s).toNat =
      (S i).toNat + (S t).toNat + (S l).toNat := by
    generalize (S i).toNat = x, (S k).toNat = y, (S s).toNat = z, (S t).toNat = w,
      (S l).toNat = v, (S j).toNat = u at *
    omega
  have z := congrArg (Nat.cast : ℕ → ℤ) add
  push_cast at z
  rw [lin k (by omega), lin j (by omega), lin s (by omega), lin i (by omega),
    lin t (by omega), lin l lm] at z
  omega

theorem all_intervals (hd : 0 < d) (hn : threshold d ≤ n) (g : Good n m S) :
    ∃ R : Finset ℕ, d*R.card ≤ n ∧
      ∀ s t, s < t → t ≤ m → s ∉ R → t ∉ R →
        ∃ W : Finset Quad, n^2 < factor d * W.card ∧ ∀ x ∈ W, broken S m s t x := by
  obtain ⟨R,b,h⟩ := simultaneous hd hn (to_marks g)
  exact ⟨R,b,fun s t st tm ns nt => ⟨_,h s t st tm ns nt,fun _ e => actual_blocks g e⟩⟩

#print axioms all_intervals

lemma unpack {s t : ℕ} {x : Quad} (b : broken S m s t x) :
    x.1.1 < s ∧ s < t ∧ t < x.1.2 ∧ x.1.2 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 ≤ m ∧
    S x.1.2 - S x.1.1 - (S t - S s) = S x.2.2 - S x.2.1 := by
  obtain ⟨⟨i,k⟩,j,l⟩ := x
  obtain ⟨a,h,c,e,f,lm,eq⟩ := b
  rw [block _ _ _ a.le,block _ _ _ c.le,block _ _ _ f.le] at eq
  exact ⟨a,h,c,e,f,lm,by dsimp; omega⟩

lemma inject_pairs (g : Good n m S) {s t : ℕ} {W : Finset Quad}
    (hw : ∀ x ∈ W, broken S m s t x) :
    Set.InjOn Prod.fst (↑W : Set Quad) ∧ Set.InjOn Prod.snd (↑W : Set Quad) := by
  constructor <;> intro x hx y hy eq <;>
    obtain ⟨⟨i,k⟩,j,l⟩ := x <;> obtain ⟨⟨u,v⟩,w,z⟩ := y <;>
    have X := unpack (hw _ hx) <;> have Y := unpack (hw _ hy) <;>
    simp only [Prod.mk.injEq] at X Y eq
  · obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨rfl,rfl⟩ := g.2.2.2 j l w z (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl
  · obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨rfl,rfl⟩ := g.2.2.2 i k u v (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl

def touch (E : Finset ℕ) (x : Quad) : Prop :=
  x.1.1 ∈ E ∨ x.1.2 ∈ E ∨ x.2.1 ∈ E ∨ x.2.2 ∈ E

lemma damaged_bound (g : Good n m S) {s t : ℕ} {W : Finset Quad}
    (hw : ∀ x ∈ W, broken S m s t x) (E : Finset ℕ)
    (all : ∀ x ∈ W, touch E x) : W.card ≤ 4*E.card*(n+1) := by
  let I := range (n+1)
  let B := E ×ˢ I ∪ I ×ˢ E
  have bsize : B.card ≤ 2*E.card*(n+1) := by
    apply (card_union_le _ _).trans
    rw [card_product,card_product,show I.card = n+1 from card_range _,Nat.mul_comm (n+1)]
    exact le_of_eq (by ring)
  have hmn := mn_bound g
  let U := W.filter (fun x => x.1 ∈ B)
  let V := W.filter (fun x => x.2 ∈ B)
  have apart : W ⊆ U ∪ V := by
    intro x hx
    have q := unpack (hw x hx)
    have a : x.1.1 ∈ I := mem_range.mpr (by omega)
    have b : x.1.2 ∈ I := mem_range.mpr (by omega)
    have c : x.2.1 ∈ I := mem_range.mpr (by omega)
    have d : x.2.2 ∈ I := mem_range.mpr (by omega)
    simp only [U,V,B,mem_union,mem_filter,hx,true_and,mem_product,a,b,c,d,and_true]
    rcases all x hx with e|e|e|e <;> tauto
  have one {f : Quad → ℕ × ℕ} (inj : Set.InjOn f (↑W : Set Quad)) :
      (W.filter fun x => f x ∈ B).card ≤ B.card := by
    rw [← card_image_iff.mpr (show Set.InjOn f (↑(W.filter fun x => f x ∈ B) : Set Quad)
      from fun _ a _ b e => inj (mem_filter.mp a).1 (mem_filter.mp b).1 e)]
    exact card_le_card (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2))
  have ij := inject_pairs g hw
  have ul : U.card ≤ B.card := one ij.1
  have vl : V.card ≤ B.card := one ij.2
  have wc := (card_le_card apart).trans (card_union_le _ _)
  calc
    _ ≤ 2*E.card*(n+1)+2*E.card*(n+1) := wc.trans (Nat.add_le_add (ul.trans bsize) (vl.trans bsize))
    _ = _ := by ring

/-- All changes to prefix values satisfying the displayed constraints use
the same exceptional set of deletion endpoints. No validity assumption on U. -/
theorem stable (hd : 0 < d) (hn : threshold d ≤ n) (g : Good n m S) :
    ∃ R : Finset ℕ, d*R.card ≤ n ∧
      ∀ s t, s < t → t ≤ m → s ∉ R → t ∉ R →
      ∀ E : Finset ℕ, 16*factor d*E.card ≤ n →
      ∀ U : ℕ → ℤ, (∀ v ≤ m, v ∉ E → U v = S v) → U t - U s = S t - S s →
        ∃ W : Finset Quad, n^2 < 2*factor d * W.card ∧
          ∀ x ∈ W, broken U m s t x ∧ ¬ touch E x := by
  obtain ⟨R,sz,all⟩ := all_intervals hd hn g
  refine ⟨R,sz,?_⟩
  intro s t st tm ns nt E es U same endpoints
  obtain ⟨W,count,hw⟩ := all s t st tm ns nt
  let P := W.filter (touch E)
  let Q := W.filter (fun x => ¬ touch E x)
  have sum : P.card + Q.card = W.card := card_filter_add_card_filter_not _
  have pbound : P.card ≤ 4*E.card*(n+1) :=
    damaged_bound g (fun x h => hw x (mem_filter.mp h).1) E (fun _ h => (mem_filter.mp h).2)
  refine ⟨Q,?_,?_⟩
  · have np := mn_bound g
    have b : 2*factor d * P.card ≤ n^2 := calc
      _ ≤ 2*factor d * (4*E.card*(n+1)) := Nat.mul_le_mul_left _ pbound
      _ ≤ 2*factor d * (4*E.card*(2*n)) := by gcongr; omega
      _ = 16*factor d * E.card * n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ es
      _ = n^2 := by ring
    rw [← sum,mul_add] at count
    rw [Nat.mul_assoc 2] at b ⊢
    omega
  intro x h
  obtain ⟨a,nx⟩ := mem_filter.mp h
  refine ⟨?_,nx⟩
  obtain ⟨⟨i,k⟩,j,l⟩ := x
  obtain ⟨p,q,r,e,f,lm,eq⟩ := unpack (hw _ a)
  dsimp only at p r e f lm eq
  simp only [touch,not_or] at nx
  refine ⟨p,q,r,e,f,lm,?_⟩
  rw [block _ _ _ p.le,block _ _ _ r.le,block _ _ _ f.le]
  rw [same i (by omega) nx.1,same k (by omega) nx.2.1,
    same j (by omega) nx.2.2.1,same l lm nx.2.2.2]
  omega

#print axioms stable
end Echo357

