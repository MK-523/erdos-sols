import RepairDef

/-! Route a damaged lower window to an integer it is missing, or retain
a centered replacement whose middle value is absent. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2300000

/-- If the interior is dirty, charge an interior hole. If the left
endpoint is missing, restore the centered run whenever possible.
Otherwise inspect the right endpoint and then the standard run. -/
theorem route_exists (S : ℕ → ℕ) (m : ℕ) {n t : ℕ}
    (_large : 300 ≤ n) (ht : t ∈ candidates n) : ∃ z, Route S m t z := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  by_cases clean : interior S m t
  · by_cases left : 5*t ∈ values S m
    · by_cases right : 5*t+5 ∈ values S m
      · refine ⟨6*t+5,Or.inr (Or.inl ⟨rfl,?_⟩)⟩
        intro x hx
        obtain ⟨xl,xr⟩ := mem_Icc.mp hx
        by_cases e : x = 5*t
        · rwa [e]
        by_cases e' : x = 5*t+5
        · rwa [e']
        exact clean x (mem_Icc.mpr (by omega))
      · exact ⟨5*t+5,Or.inl ⟨right,Or.inr (Or.inr ⟨rfl,clean⟩)⟩⟩
    · by_cases prev : interior S m (t-1)
      · refine ⟨6*t+2,Or.inr (Or.inr ⟨rfl,left,?_⟩)⟩
        intro x hx diff
        obtain ⟨xl,xr⟩ := mem_Icc.mp hx
        rcases lt_or_gt_of_ne diff with lt|gt
        · exact prev x (mem_Icc.mpr (by omega))
        · exact clean x (mem_Icc.mpr (by omega))
      · exact ⟨5*t,Or.inl ⟨left,Or.inr (Or.inl ⟨rfl,prev⟩)⟩⟩
  · unfold interior at clean
    obtain ⟨x,hx⟩ := not_forall.mp clean
    obtain ⟨xm,miss⟩ := Classical.not_imp.mp hx
    obtain ⟨xl,xr⟩ := mem_Icc.mp xm
    exact ⟨x,Or.inl ⟨miss,Or.inl (by omega)⟩⟩

variable {S : ℕ → ℕ} {m n t u z : ℕ}

/-- Two different parameters cannot charge the same shared endpoint.
The lower index would have a clean interior, the higher index would
require exactly that same interior to be dirty. -/
private lemma route_separate (large : 300 ≤ n) (ht : t ∈ candidates n)
    (hu : u ∈ candidates n) (a : Route S m t z) (b : Route S m u z)
    (lt : t < u) : False := by
  obtain ⟨tl,tr⟩ := mem_Icc.mp ht
  obtain ⟨ul,ur⟩ := mem_Icc.mp hu
  rcases a with ⟨_,a⟩|⟨e,_⟩|⟨e,_,_⟩ <;>
    rcases b with ⟨_,b⟩|⟨e',_⟩|⟨e',_,_⟩ <;> try omega
  rcases a with a|a|⟨endpt,clean⟩ <;> try omega
  rcases b with b|⟨start,dirty⟩|b <;> try omega
  rw [show u-1=t by omega] at dirty
  exact dirty clean

theorem route_inj (large : 300 ≤ n) (ht : t ∈ candidates n) (hu : u ∈ candidates n)
    (a : Route S m t z) (b : Route S m u z) : t = u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · exact False.elim (route_separate large ht hu a b lt)
  · exact eq
  · exact False.elim (route_separate large hu ht b a gt)

theorem route_small (_large : 300 ≤ n) (ht : t ∈ candidates n)
    (a : Route S m t z) (h : 9*z ≤ 5*n) : z ∈ holes S m n := by
  obtain ⟨tl,tr⟩ := mem_Icc.mp ht
  rcases a with ⟨miss,wherein⟩|⟨e,_⟩|⟨e,_,_⟩
  · exact mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩
  · omega
  · omega

#print axioms route_exists
#print axioms route_inj
#print axioms route_small
end Credit357
