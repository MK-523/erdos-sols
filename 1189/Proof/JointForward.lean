import JointForwardGrid

/-! # Forward coverage after the ordinary triggers
All residues are fixed before the gate vector and the selected primes are
known. Every entry in the extra-trigger stock is used at its intended prime. -/
noncomputable section
namespace E1189.Joint.Forward
open Finset Sharp Extra
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {m R D : ℕ} {N : ℕ → ℕ} {P : Fin m → Type}
  [∀ i, Fintype (P i)] {J : Type} {Q : J → Type}
  {b : Book (Prime m N) Q}

variable (z : b.Frame N D) (a : Point P)

theorem cover (rp : 0 < R) (lim : z.sets.card ≤ R) (complete : Complete z R) :
    ∃ (ex : Stock N a z.sets R → Fin R) (cross : ℕ → Prime m N → Fin R),
      ∀ (v : Vectors a) (s : Book.Choices N) (q : ∀ j, Q j) (w : Prime m N → Fin R),
      (∃ t, w (z.sel s (pivot a v)) = ex ⟨v,s (pivot a v),t⟩) ∨
      ∃ l ∈ b.labels, b.lg l ⊆ (active a v.val).image (z.sel s) ∧
        (∀ i ∈ b.md l, b.pick l i = q i) ∧ (∀ p ∈ b.lg l, w p = cross l p) := by
  obtain ⟨c,inj⟩ := paint z.sets rp lim
  refine ⟨block a z.sets c inj,hit z c,?_⟩
  intro v s q w
  rcases split_color a z.sets c inj v (N:=N) (s (pivot a v)) (w (z.sel s (pivot a v))) with h|h
  · exact Or.inl h
  obtain ⟨T,ht,sub,mem,top⟩ := h
  obtain ⟨l,hl,e,matchQ,matchW⟩ := cross_hit z c complete T ht (pivot a v) mem
    (fun j hj => le_max' _ _ (sub hj)) s q w top
  exact Or.inr ⟨l,hl,e.trans_subset (image_subset_image sub),matchQ,matchW⟩

theorem pivot_lt (v : Vectors a) : pivot a v < m :=
  mem_range.mp (sub_active a v.val (max'_mem _ _))

def prime (l : Stock N a z.sets R) : Prime m N :=
  ⟨⟨pivot a l.1,pivot_lt a l.1⟩,l.2.1⟩

theorem prime_at (std : ∀ s j (hj : j < m), z.sel s j = ⟨⟨j,hj⟩,s j⟩)
    (v : Vectors a) (s : Book.Choices N) (t : Fin (R - colors a z.sets v)) :
    z.sel s (pivot a v) = prime z a (R:=R) ⟨v,s (pivot a v),t⟩ :=
  std s _ (pivot_lt a v)

variable {W : Prime m N → Type} {Y : Sigma Q → Type}
  (keep : ∀ i, Fin R → W i) (one : ∀ j, Y j)

theorem cover_values (rp : 0 < R) (lim : z.sets.card ≤ R) (complete : Complete z R)
    (std : ∀ s j (hj : j < m), z.sel s j = ⟨⟨j,hj⟩,s j⟩) :
    ∃ (ex : ∀ l : Stock N a z.sets R, W (prime z a l))
      (cross : ℕ → ∀ p : Prime m N, W p),
      ∀ (v : Vectors a) (s : Book.Choices N) (q : ∀ j, Q j)
        (w : ∀ i, W i) (y : ∀ j, Y j),
      (∀ p ∈ (active a v.val).image (z.sel s), ∃ r, w p = keep p r) →
      (∀ j, y ⟨j,q j⟩ = one ⟨j,q j⟩) →
      (∃ l : Stock N a z.sets R, l.1 = v ∧ w (prime z a l) = ex l) ∨
      ∃ l ∈ b.labels, (∀ p ∈ b.lg l, w p = cross l p) ∧ (∀ j ∈ b.medium l, y j = one j) := by
  obtain ⟨ex,cross,all⟩ := cover z a rp lim complete
  refine ⟨fun l => keep _ (ex l),fun l p => keep p (cross l p),?_⟩
  intro v s q w y large medium
  have extend (p : Prime m N) :
      ∃ r, p ∈ (active a v.val).image (z.sel s) → w p = keep p r := by
    by_cases hp : p ∈ (active a v.val).image (z.sel s)
    · obtain ⟨r,hr⟩ := large _ hp
      exact ⟨r,fun _ => hr⟩
    exact ⟨⟨0,rp⟩,fun h => (hp h).elim⟩
  choose r hr using extend
  rcases all v s q r with h|h
  · obtain ⟨t,ht⟩ := h
    refine Or.inl ⟨⟨v,s (pivot a v),t⟩,rfl,?_⟩
    dsimp only
    rw [←prime_at z a std v s t,←ht]
    exact hr _ (mem_image_of_mem _ (max'_mem _ _))
  obtain ⟨l,hl,sub,pick,read⟩ := h
  refine Or.inr ⟨l,hl,fun p hp => (hr _ (sub hp)).trans (congrArg (keep p) (read p hp)),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [Book.coord,pick _ hj]
  exact medium j

#print axioms cover
#print axioms cover_values
end E1189.Joint.Forward
