import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Echo357
open Finset
set_option maxHeartbeats 900000
theorem small_step (v : ℕ → ℝ) (J : ℕ) (e : ℝ) (budget : v J - v 0 < J*e) :
    ∃ j < J, v (j+1) - v j < e := by
  by_contra bad
  have lower (j : ℕ) (hj : j < J) : e ≤ v (j+1)-v j :=
    le_of_not_gt fun h => bad ⟨j,hj,h⟩
  have telescope (j : ℕ) (hj : j ≤ J) : (j:ℝ)*e ≤ v j - v 0 := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul,one_mul]
      linarith [ih (by omega),lower i (by omega)]
  exact (not_lt_of_ge (telescope J le_rfl)) budget

/-- Choose two groups of ranks separated by a prescribed integer distance. -/
theorem split_by_rank {α : Type} (P : Finset α) (f : α → ℕ)
    (inj : Set.InjOn f (↑P : Set α)) (b c d : ℕ) (sz : b+c+d ≤ P.card) :
    ∃ A B : Finset α, A ⊆ P ∧ B ⊆ P ∧ A.card = b ∧ B.card = c ∧
      ∀ a ∈ A, ∀ z ∈ B, f a+d ≤ f z := by
  classical
  let S := P.image f
  have eq : S.card = P.card := card_image_iff.mpr inj
  let E := S.orderEmbOfFin eq
  let g (i : ℕ) := if h : i < P.card then E ⟨i,h⟩ else 0
  have mono (i j : ℕ) (lt : i < j) (hi : j < P.card) : g i < g j := by
    dsimp only [g]
    rw [dif_pos (lt.trans hi),dif_pos hi]
    exact E.strictMono (show (⟨i,lt.trans hi⟩ : Fin P.card) < ⟨j,hi⟩ from lt)
  have step (i j : ℕ) (le : i ≤ j) (hi : j < P.card) : g i + (j-i) ≤ g j := by
    induction j, le using Nat.le_induction with
    | base => simp
    | succ j ij ih =>
      have := mono j (j+1) (by omega) hi
      have h := ih (by omega)
      omega
  let choice (I : Finset ℕ) := P.filter fun a => f a ∈ I.image g
  have size (I : Finset ℕ) (inside : ∀ i ∈ I, i < P.card) :
      (choice I).card = I.card := by
    have exactimage : (choice I).image f = I.image g := by
      ext y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have mem : g i ∈ P.image f := by
          dsimp only [g]
          rw [dif_pos (inside i hi)]
          exact S.orderEmbOfFin_mem eq _
        obtain ⟨x,hx,ex⟩ := mem_image.mp mem
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ex.symm ▸ hy⟩,ex⟩
    have inj' : Set.InjOn f (↑(choice I) : Set α) := by
      intro x hx y hy h
      exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
    rw [← card_image_iff.mpr inj',exactimage]
    apply card_image_iff.mpr
    intro i hi j hj h
    rcases lt_trichotomy i j with a | a | a
    · exact False.elim ((mono i j a (inside j hj)).ne h)
    · exact a
    · exact False.elim ((mono j i a (inside i hi)).ne h.symm)
  refine ⟨choice (range b),choice (Ico (b+d) (b+d+c)),filter_subset _ _,
    filter_subset _ _,?_,?_,?_⟩
  · rw [size,card_range]
    intro i hi
    have := mem_range.mp hi
    omega
  · rw [size,Nat.card_Ico]
    · omega
    intro i hi
    have := mem_Ico.mp hi
    omega
  · intro a ha z hz
    obtain ⟨i,hi,ig⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨j,hj,jg⟩ := mem_image.mp (mem_filter.mp hz).2
    have := mem_range.mp hi
    have := mem_Ico.mp hj
    have := step i j (by omega) (by omega)
    omega

theorem subcell (P : Finset ℕ) (b : ℕ) (sz : 4*b ≤ P.card) :
    ∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧ A.card = b ∧ B.card = b ∧
      ∀ a ∈ A, ∀ d ∈ B, a+b ≤ d :=
  split_by_rank P id (fun _ _ _ _ h => h) b b b (by omega)

theorem inner_cell (P : Finset (ℕ × ℕ)) (b : ℕ)
    (first : Set.InjOn Prod.fst (↑P : Set (ℕ × ℕ)))
    (second : Set.InjOn Prod.snd (↑P : Set (ℕ × ℕ))) (sz : 8*b ≤ P.card) :
    ∃ A B T : Finset (ℕ × ℕ), A ⊆ P ∧ B ⊆ P ∧ T ⊆ P ∧ A.card = b ∧
      B.card = b ∧ T.card = b ∧
      ∀ a ∈ A, ∀ d ∈ B, ∀ t ∈ T, a.1+b ≤ t.1 ∧ t.2+b ≤ d.2 := by
  obtain ⟨A,R,ha,hr,ca,cr,ar⟩ := split_by_rank P Prod.fst first b (4*b) b (by omega)
  have rsecond : Set.InjOn Prod.snd (↑R : Set (ℕ × ℕ)) :=
    fun _ x _ y e => second (hr x) (hr y) e
  obtain ⟨T,B,ht,hb,ct,cb,tb⟩ := split_by_rank R Prod.snd rsecond b b b (by omega)
  exact ⟨A,B,T,ha,hb.trans hr,ht.trans hr,ca,cb,ct,
    fun a x d y t z => ⟨ar a x t (ht z),tb t z d y⟩⟩

end Echo357

#print axioms Echo357.small_step
#print axioms Echo357.subcell
#print axioms Echo357.inner_cell

