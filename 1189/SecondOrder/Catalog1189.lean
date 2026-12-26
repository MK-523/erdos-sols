import Structure1189

/-!
# Check the definitions against the covering-set questions

The comparison uses the predicates from Formal Conjectures, Erdős 1189,
commit 573f52e92af7af89f2d5edb40592f00a0f971517. Here we use the local
definitions of validity and residue coverage to present those predicates.
In particular validity is repeated inside the proper-subset test. This
module does not depend on the conjecture statements in that repository.
-/
noncomputable section
namespace E1189.Catalog
open Finset Real Filter Topology

def covers (M : Finset ℕ) := Valid M ∧ Covers M
def irreducible (M : Finset ℕ) := covers M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ covers N
def count (k : ℕ) := {M : Finset ℕ | irreducible M ∧ M.card = k}.ncard
def largest (k : ℕ) : Set ℕ :=
  {n | ∃ M : Finset ℕ, irreducible M ∧ M.card = k ∧ IsGreatest (M : Set ℕ) n}

theorem same (M : Finset ℕ) : irreducible M ↔ Irred M := by
  constructor
  · rintro ⟨⟨hM,h⟩,hN⟩
    exact ⟨hM,h, fun N sub cov => hN N sub ⟨fun m hm => hM m (sub.1 hm),cov⟩⟩
  · rintro ⟨hM,h,hN⟩
    exact ⟨⟨hM,h⟩,fun N sub cov => hN N sub cov.2⟩

theorem count_eq (k : ℕ) : count k = Results.I k := by
  unfold count Results.I
  simp_rw [same]

theorem largest_eq (k : ℕ) : largest k = Largest k := by
  have aux {M : Finset ℕ} (h : Irred M) : IsGreatest (M : Set ℕ) (M.sup id) :=
    ⟨max_member h,fun _ hm => Finset.le_sup (f:=id) hm⟩
  ext n
  constructor
  · rintro ⟨M,h,hk,hn⟩
    exact ⟨M,(same M).mp h,hk,(aux ((same M).mp h)).unique hn⟩
  · rintro ⟨M,h,hk,rfl⟩
    exact ⟨M,(same M).mpr h,hk,aux h⟩

def extremes (k : ℕ) : ℕ × ℕ := (Hyper.divisorMinimum k, 3 * 2^(k-3))

theorem extremes_spec (k : ℕ) (hk : ∃ M : Finset ℕ, irreducible M ∧ M.card = k) :
    IsLeast (largest k) (extremes k).1 ∧ IsGreatest (largest k) (extremes k).2 := by
  obtain ⟨M,h,rfl⟩ := hk
  have h5 := admissible ((same M).mp h)
  rw [largest_eq]
  exact ⟨(Results.minimum _ _).mpr ⟨h5,rfl⟩, exact_maximum _ h5⟩

theorem recurrence_limit :
    Tendsto (fun k : ℕ => (Hyper.divisorMinimum k:ℝ)/k)
      atTop (𝓝 (1/(1-log 2))) := by
  apply minimumTree_limit.congr'
  filter_upwards [eventually_ge_atTop 5] with k hk
  have ht := (minimumTree_spec k (minimumTree.eval k)).mpr ⟨hk,rfl⟩
  rw [((Results.minimum k _).mp ht).2]

#print axioms count_eq
#print axioms extremes_spec
#print axioms recurrence_limit
end E1189.Catalog
