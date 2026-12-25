import JointExtraFunding

/-! # Fixing the support colors and extra triggers simultaneously
At each vector, the prescribed extra labels index exactly the complement
of the colors of the supports touching the pivotal group. -/
noncomputable section
namespace E1189.Joint.Forward
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {m R D : ℕ} {N : ℕ → ℕ} {P : Fin m → Type}
  [∀ i, Fintype (P i)] {J : Type} {Q : J → Type}
  {b : Book (Prime m N) Q}

variable (a : Point P) (F : Finset (Finset ℕ))

theorem paint (rp : 0 < R) (lim : F.card ≤ R) :
    ∃ c : Finset ℕ → Fin R, Set.InjOn c ↑F := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥F ≤ Fintype.card (Fin R) by simpa using lim)
  let c (s : Finset ℕ) := if h : s ∈ F then e ⟨s,h⟩ else ⟨0,rp⟩
  refine ⟨c,?_⟩
  intro S hS T hT eq
  rw [show c S = e ⟨S,hS⟩ from dif_pos hS,show c T = e ⟨T,hT⟩ from dif_pos hT] at eq
  exact congrArg Subtype.val (e.injective eq)

variable (c : Finset ℕ → Fin R) (inj : Set.InjOn c ↑F)

def possibilities (v : Vectors a) :=
  touching (F.filter (· ⊆ active a v.val)) (pivot a v)

def denied (v : Vectors a) := univ \ (possibilities a F v).image c

include inj in
theorem denied_size (v : Vectors a) : (denied a F c v).card = R - colors a F v := by
  rw [denied,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_iff.mpr]
  · rfl
  exact inj.mono (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).1)

include inj in
def arrange (v : Vectors a) : Fin (R - colors a F v) ≃ ↥(denied a F c v) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (denied_size a F c inj v))).symm

include inj in
def block (l : Stock N a F R) : Fin R := (arrange a F c inj l.1 l.2.2).val

include inj in
theorem split_color (v : Vectors a) (p : Fin (N (pivot a v))) (r : Fin R) :
    (∃ t, r = block a F c inj (N:=N) ⟨v,p,t⟩) ∨
    ∃ T ∈ F, T ⊆ active a v.val ∧ pivot a v ∈ T ∧ r = c T := by
  by_cases h : r ∈ denied a F c v
  · obtain ⟨t,eq⟩ := (arrange a F c inj v).surjective ⟨r,h⟩
    exact Or.inl ⟨t,(congrArg Subtype.val eq).symm⟩
  have mem : r ∈ (possibilities a F v).image c :=
    by_contra fun hm => h (mem_sdiff.mpr ⟨mem_univ _,hm⟩)
  obtain ⟨T,hT,e⟩ := mem_image.mp mem
  obtain ⟨hT,atTop⟩ := mem_filter.mp hT
  obtain ⟨hT,sub⟩ := mem_filter.mp hT
  exact Or.inr ⟨T,hT,sub,atTop,e.symm⟩

#print axioms paint
#print axioms split_color
end E1189.Joint.Forward
