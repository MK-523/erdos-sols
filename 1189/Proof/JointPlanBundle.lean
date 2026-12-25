import JointPlanRow

/-! # Grouping all labels by the row recovered from their axes -/
noncomputable section
namespace E1189.Joint.Plan
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J] {Q : J → Type} [∀ j, Fintype (Q j)]
  {m d R D : ℕ} {N : ℕ → ℕ} {b : Book (Prime m N) Q} {z : b.Frame N D}
  (c : Plan z d R)

def tuple (P : Finset (Prime m N)) (T : Finset (Sigma Q)) :=
  b.labels.filter fun l => b.lg l = P ∧ b.medium l = T

def bundle : c.Row → Finset c.Label
  | .inl _ => univ.image c.gt
  | .inr (.inl i) => univ.image fun l : c.LS i => c.sl ⟨i,l⟩
  | .inr (.inr (.inl j)) => univ.image fun l : c.MS j => c.sm ⟨j,l⟩
  | .inr (.inr (.inr (.inl p))) =>
      univ.image fun l : (c.big p).Label => c.bg ⟨p,l⟩
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      univ.image fun l : (c.mid q).Label => c.mi ⟨q,l⟩
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) =>
      (bin (position (R:=R) c.zero z.sets) univ p.1.val p.2).image c.ex
  | .inr (.inr (.inr (.inr (.inr (.inr (P,T)))))) =>
      (tuple (b:=b) P T).attach.image fun l =>
        c.cr ⟨l.val,(mem_filter.mp l.property).1⟩

theorem in_bundle (l : c.Label) : l ∈ c.bundle (c.row l) := by
  rcases l with g|⟨i,l⟩|⟨j,l⟩|⟨p,l⟩|⟨q,l⟩|l|l
  · exact mem_image_of_mem _ (mem_univ g)
  · exact mem_image_of_mem _ (mem_univ l)
  · exact mem_image_of_mem _ (mem_univ l)
  · exact mem_image_of_mem _ (mem_univ l)
  · exact mem_image_of_mem _ (mem_univ l)
  · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ l,rfl⟩)
  let u : ↥(tuple (b:=b) (b.lg l.val) (b.medium l.val)) :=
    ⟨l.val,mem_filter.mpr ⟨l.property,rfl,rfl⟩⟩
  exact mem_image_of_mem _ (mem_attach _ u)

theorem bundle_contains (hm : 2 ≤ m) (hd : 1 ≤ d) (l : c.Label) :
    (univ.filter (fun k => c.axes k = c.axes l)) ⊆ c.bundle (c.row l) := by
  intro k hk
  rw [←c.same_row hm hd (mem_filter.mp hk).2]
  exact c.in_bundle k

theorem reel_count {K : Type} {n v a : ℕ} (L : Reel K n v a) : Fintype.card L.Label ≤ n := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  have := L.size
  omega

#print axioms bundle_contains
end E1189.Joint.Plan
