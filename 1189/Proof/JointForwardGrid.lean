import JointForwardColor

/-! # A fixed grid position for every large tuple
Outside the greatest group, the grid indexes all functions to Fin R.
The greatest group always gets the support's original color. -/
noncomputable section
namespace E1189.Joint.Forward
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {m R D : ℕ} {N : ℕ → ℕ} {P : Fin m → Type}
  [∀ i, Fintype (P i)] {J : Type} {Q : J → Type}
  {b : Book (Prime m N) Q}

def index (R : ℕ) (T : Finset ℕ) (h : T.Nonempty) :
    (↥(T.erase (T.max' h)) → Fin R) ≃ Fin (R^(T.card-1)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_erase_of_mem (max'_mem _ _)])

def grid (c : Finset ℕ → Fin R) (T : Finset ℕ) (n j : ℕ) : Fin R :=
  if h : T.Nonempty then
    if k : n < R^(T.card-1) then
      if hj : j ∈ T.erase (T.max' h) then
        (index R T h).symm ⟨n,k⟩ ⟨j,hj⟩
      else c T
    else c T
  else c T

theorem grid_all (c : Finset ℕ → Fin R) (T : Finset ℕ) (j : ℕ)
    (mem : j ∈ T) (pivot : ∀ i ∈ T, i ≤ j)
    (w : ℕ → Fin R) (top : w j = c T) :
    ∃ n < R^(T.card-1), ∀ i ∈ T, w i = grid c T n i := by
  have h : T.Nonempty := ⟨j,mem⟩
  have eq := (max'_eq_iff T h j).mpr ⟨mem,pivot⟩
  let r : ↥(T.erase (T.max' h)) → Fin R := fun i => w i.val
  let n := index R T h r
  refine ⟨n.val,n.isLt,?_⟩
  intro i hi
  rw [grid,dif_pos h,dif_pos n.isLt]
  by_cases hj : i = j
  · subst i
    rw [dif_neg (by rw [eq]; exact notMem_erase _ _)]
    exact top
  have hi' : i ∈ T.erase (T.max' h) := mem_erase.mpr ⟨hj ∘ (·.trans eq),hi⟩
  rw [dif_pos hi']
  exact (congrFun ((index R T h).symm_apply_apply r) ⟨i,hi'⟩).symm

variable (z : b.Frame N D)

def Complete (R : ℕ) : Prop :=
  ∀ T ∈ z.sets, ∀ s : Book.Choices N, ∀ n < R^(T.card-1), ∀ q : ∀ j, Q j,
    ∃ l ∈ b.labels, b.lg l = T.image (z.sel s) ∧ b.position l = n ∧
      ∀ j ∈ b.md l, b.pick l j = q j

def hit (c : Finset ℕ → Fin R) (l : ℕ) (p : Prime m N) :=
  grid c ((b.lg l).image z.g) (b.position l) (z.g p)

theorem projection (T : Finset ℕ) (ht : T ∈ z.sets) (s : Book.Choices N) :
    (T.image (z.sel s)).image z.g = T := by
  rw [image_image]
  exact (image_congr (g:=id) (fun i hi => z.sectionAt s i ((z.size _ ht).2.2 hi))).trans image_id

theorem cross_hit (c : Finset ℕ → Fin R) (complete : Complete z R)
    (T : Finset ℕ) (ht : T ∈ z.sets) (j : ℕ) (mem : j ∈ T) (pivot : ∀ i ∈ T, i ≤ j)
    (s : Book.Choices N) (q : ∀ j, Q j) (w : Prime m N → Fin R)
    (top : w (z.sel s j) = c T) :
    ∃ l ∈ b.labels, b.lg l = T.image (z.sel s) ∧
      (∀ i ∈ b.md l, b.pick l i = q i) ∧ (∀ p ∈ b.lg l, w p = hit z c l p) := by
  obtain ⟨n,hn,reads⟩ := grid_all c T j mem pivot (fun i => w (z.sel s i)) top
  obtain ⟨l,hl,lg,pos,md⟩ := complete T ht s n hn q
  refine ⟨l,hl,lg,md,?_⟩
  intro p hp
  rw [lg] at hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  rw [hit,lg,projection z T ht s,pos,z.sectionAt s i ((z.size _ ht).2.2 hi)]
  exact reads i hi

#print axioms grid_all
#print axioms cross_hit
end E1189.Joint.Forward
