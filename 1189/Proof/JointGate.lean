import JointFrame
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}
namespace Book
variable (b : Book I Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
variable {F : Finset (Finset ℕ)} {T : Finset ℕ}
variable {N : ℕ → ℕ} {m : ℕ} {lo : I → ℕ}
namespace Frame
variable {b : Book I Q} {z : b.Frame N D}
variable (h : b.Parameters D A R x U r) (hr : Room I D U z.G.card lo)
variable {V : Type} [Fintype V] (v : Layer z lo R x)

def gate (h : b.Parameters D A R x U r) (hr : Room I D U z.G.card lo) (v : Layer z lo R x) : Gate J ℕ I (fun j => (a j).Space) N (rate N z.sets.card D)
      z.sets.card R D (sigma z.sets.card D) x where
  active := v.active
  top := v.pivot
  selected := v.mem
  priority j hj ne := (priority z.pos).2 _ _ (lt_of_le_of_ne (v.largest j hj) ne)
  supports := z.inside v.active
  count := card_filter_le _ _
  shape t ht := by
    obtain ⟨u,w⟩ := mem_filter.mp ht
    have ⟨two,sm,_⟩ := z.size t u
    exact ⟨card_pos.mp (by omega),sm,w⟩
  free := v.free
  extra := v.extra
  residual := v.residual
  examine s := (experiment a f live h (z.inside v.active) (z.sel s) (v.select s).inj_on).trial
  space s := window a f live h hr (v.select s) (v.hit s)

def Full (v : Layer z lo R x) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
    (f : ℕ → ∀ z, W z) (live : Finset ℕ) (U : ℕ) :=
  ∀ (s : Choices N) (y : SharpMarginal.Joint a), y ∈ b.clear a f U →
    ∀ w : ∀ i, Fin (v.width s i), ∃ l ∈ b.labels, l ∈ live ∧ b.agrees a f y l ∧
      ∀ i ∈ b.lg l, (w i).val = v.hit s l i

theorem covers (all : Full v a f live U) :
    (gate a f live h hr v).CoversAll := by
  intro s y hy w
  obtain ⟨l,p,q,t,c⟩ := all s y hy w
  exact ⟨l,mem_filter.mpr ⟨p,q,t⟩,c⟩

variable (vs : V → Layer z lo R x)

def budget (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩)) (f : ℕ → ∀ z, W z) (live : Finset ℕ) (h : b.Parameters D A R x U r) (hr : Room I D U z.G.card lo) (vs : V → Layer z lo R x) : Prop :=
  ∑ v, (gate a f live h hr (vs v)).spent ≤ ∑ v, (gate a f live h hr (vs v)).need

structure Limits (z : b.Frame N D) (x R : ℕ) : Prop where
  r : 8*(z.sets.card+1)^2 ≤ R
  height : 8*(z.sets.card+1) ≤ x

theorem config (l : Limits z x R) :
    Settings z.sets.card R D (sigma z.sets.card D) (1-gapUnit z.sets.card) (1/(x:ℚ)^5) :=
  settings l.r (by exact_mod_cast l.height)
end Frame
end Book
end E1189.Joint
