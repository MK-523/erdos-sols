import SuperConnect
import ThinPair

namespace E552.Super
open E552.Defect E552.PosComb

variable {N d h x : Nat} {H : Rows} {A B : List Nat}

/-- A nontrivial separator of a regular instance satisfying the strict
two-sided bound has size at least the defect degree. -/
theorem implies_max (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (q : SuperConnected N d H) :
    E552.Thin.MaxConnected N d H := by
  intro A B h na ba nb bb sep size ap bp
  by_cases aa : 2 ≤ A.length
  · by_cases ab : 2 ≤ B.length
    · have := q A B h na ba nb bb sep size aa ab
      omega
    · have := side_bound s u reg bb na ba sep.symm bp
      omega
  · have := side_bound s u reg ba nb bb sep ap
    omega

/-- Any cut of size no greater than the defect degree achieves that
degree exactly and has a singleton side. -/
theorem minimum_form (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (q : SuperConnected N d H)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated H A B) (size : A.length+B.length+h=N)
    (ap : 0<A.length) (bp : 0<B.length) (cheap : h+d*d+1 ≤ N+d) :
    N+d = h+d*d+1 ∧ (A.length=1 ∨ B.length=1) := by
  have := implies_max s u reg q A B h na ba nb bb sep size ap bp
  refine ⟨by omega,?_⟩
  have e := q A B h na ba nb bb sep size
  omega

/-- All omitted vertices, and only those vertices, are defect neighbors
of the isolated x. -/
def StarCut (N : Nat) (H : Rows) (A B : List Nat) :=
  ∃ x, A = [x] ∧ x<N ∧ ∀ z, z<N → (z ∉ A ∧ z ∉ B ↔ Gap H x z)

private theorem singleton_case (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (ba : Valid N A)
    (nb : B.Nodup) (bb : Valid N B) (sep : Separated H A B)
    (one : A.length=1) (full : B.length+d = d*d) : StarCut N H A B := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
  have xb := ba x (by simp)
  refine ⟨x,rfl,xb,?_⟩
  intro z zb
  constructor
  · rintro ⟨out,nz⟩
    have xz : x ≠ z := fun e => out (List.mem_singleton.mpr e.symm)
    apply Classical.byContradiction
    intro no
    have nd : (z::B).Nodup := List.nodup_cons.mpr ⟨nz,nb⟩
    have bd : Valid N (z::B) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h'
      · exact zb
      · exact bb v h'
    have enlarged : Separated H [x] (z::B) := by
      intro v hv w hw
      obtain rfl := List.mem_singleton.mp hv
      rcases List.mem_cons.mp hw with rfl|h'
      · exact ⟨xz,no⟩
      · exact sep v (by simp) w h'
    have := side_bound s u reg ba nd bd enlarged (by simp)
    rw [List.length_cons] at this
    omega
  · intro gap
    exact ⟨fun hz => gap.1 (List.mem_singleton.mp hz).symm,
      fun hz => (sep x (by simp) z hz).2 gap⟩

/-- Exact characterization of all minimum vertex cuts. -/
theorem minimum_cut (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (q : SuperConnected N d H)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated H A B) (size : A.length+B.length+h=N)
    (ap : 0<A.length) (bp : 0<B.length) (cheap : h+d*d+1 ≤ N+d) :
    N+d = h+d*d+1 ∧ (StarCut N H A B ∨ StarCut N H B A) := by
  obtain ⟨eq,e⟩ := minimum_form s u reg q na ba nb bb sep size ap bp cheap
  refine ⟨eq,?_⟩
  rcases e with a|b
  · exact Or.inl (singleton_case s u reg ba nb bb sep a (by omega))
  · exact Or.inr (singleton_case s u reg bb na ba sep.symm b (by omega))

end E552.Super
