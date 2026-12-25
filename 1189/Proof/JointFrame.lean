import JointWindow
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

abbrev Choices (N : ℕ → ℕ) := ∀ j, Fin (N j)

structure Frame (N : ℕ → ℕ) (D : ℕ) where
  g : I → ℕ
  G : Finset ℕ
  sets : Finset (Finset ℕ)
  sel : Choices N → ℕ → I
  pos : ∀ j, 0 < N j
  sectionAt : ∀ s, ∀ j ∈ G, g (sel s j) = j
  size : ∀ t ∈ sets, 2 ≤ t.card ∧ t.card ≤ D ∧ t ⊆ G
  shape : ∀ l ∈ b.labels, (b.lg l).image g ∈ sets
  realize : ∀ l ∈ b.labels, ∃ s, ((b.lg l).image g).image (sel s) = b.lg l
  top : ∀ t ∈ sets, ∀ s ∈ sets, s ⊆ t → ∀ i ∈ t, (∀ j ∈ t, j ≤ i) → i ∈ s

namespace Frame
variable {b : Book I Q} (z : b.Frame N D)
def inside (T : Finset ℕ) := z.sets.filter (· ⊆ T)

theorem section_inj (s : Choices N) : Set.InjOn (z.sel s) ↑z.G := by
  intro i hi j hj eq
  rw [← z.sectionAt s i hi,eq,z.sectionAt s j hj]

theorem recover (s : Choices N) {P : Finset I} (sub : T ⊆ z.G)
    (incl : P ⊆ T.image (z.sel s)) :
    P.image z.g ⊆ T ∧ (P.image z.g).image (z.sel s) = P := by
  have hm (i) (hi : i ∈ P) : z.g i ∈ T ∧ z.sel s (z.g i) = i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (incl hi)
    rw [z.sectionAt s _ (sub hj)]
    exact ⟨hj,rfl⟩
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hm _ hj).1
  rw [image_image]
  exact (image_congr (g:=id) (fun i hi => (hm i hi).2)).trans image_id

theorem no_singleton (i : ℕ) : z.inside {i} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨u,v⟩ := mem_filter.mp hs
  have := (z.size _ u).1.trans (card_le_card v)
  simp at this

theorem thin {S : Finset ℕ} (m : S ∈ z.inside T) : S ⊆ T := (mem_filter.mp m).2

structure Layer (z : b.Frame N D) (lo : I → ℕ) (R x : ℕ) where
  active : Finset ℕ
  sub : active ⊆ z.G
  pivot : ℕ
  mem : pivot ∈ active
  largest : ∀ j ∈ active, j ≤ pivot
  free : ∀ j, Fin (N j) → ℕ
  extra : ∀ j, Fin (N j) → ℕ
  residual : ∀ j ∈ active, ∀ p, R ≤ free j p + extra j p
  width : Choices N → I → ℕ
  hit : Choices N → ℕ → I → ℕ
  compat : ∀ s, ∀ j ∈ active, width s (z.sel s j) = free j (s j)
  broad : ∀ s, ∀ i ∉ active.image (z.sel s), lo i ≤ width s i
  cap : active ∈ z.sets → ∀ s : Choices N, volume (fun j => free j (s j)) active ≤ x

namespace Layer
variable {z : b.Frame N D} (v : Layer z lo R x)

theorem select (s : Choices N) :
    Selection b v.active (z.inside v.active) (z.sel s)
      (fun j => v.free j (s j)) (v.width s) lo z.G.card := by
  refine ⟨card_le_card v.sub,(z.section_inj s).mono v.sub,v.compat s,v.broad s,
    fun _ h => z.thin h,?_⟩
  intro l hl incl
  obtain ⟨sub,eq⟩ := z.recover s v.sub incl
  exact ⟨_,mem_filter.mpr ⟨z.shape l hl,sub⟩,eq⟩

end Layer
end Frame
end Book
end E1189.Joint
