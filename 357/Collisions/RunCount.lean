import Bands

namespace Credit357
open Finset

def targets (a b q : ℕ) : Finset ℕ :=
  Icc (a/q+1) (b/(q+1)-1)

def intact (S : ℕ → ℕ) (m q t : ℕ) : Prop :=
  (∀ x ∈ Icc (q*t) (q*t+q), x ∈ values S m) ∧
  (∀ x ∈ Icc ((q+1)*t+1) ((q+1)*t+q), x ∈ values S m)

noncomputable def survivors (S : ℕ → ℕ) (m a b q : ℕ) : Finset ℕ := by
  classical
  exact (targets a b q).filter (intact S m q)

/-- A missing value spoils at most two lower windows, since adjacent
lower windows share an endpoint. Upper windows are pairwise disjoint. -/
theorem survivor_count (S : ℕ → ℕ) (m a b q : ℕ) (qp : 0 < q) :
    b/(q+1) ≤ a/q + (survivors S m a b q).card +
      3*(Icc (a+1) b \ values S m).card + 2 := by
  classical
  let H := Icc (a+1) b \ values S m
  have qp' : 0 < q+1 := Nat.succ_pos _
  have cover : targets a b q ⊆
      ((survivors S m a b q ∪ H.image (fun x => x/q)) ∪
        H.image (fun x => x/q-1)) ∪ H.image (fun x => x/(q+1)) := by
    intro t ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    have left : a < q*t := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul qp).mp lo
    have right : (q+1)*t+(q+1) ≤ b := by
      rw [← Nat.mul_succ,Nat.mul_comm]
      have tp : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le (a/q)) lo
      exact (Nat.le_div_iff_mul_le qp').mp (by omega)
    have comp : (q+1)*t = q*t + t := Nat.succ_mul q t
    rw [mem_union,mem_union,mem_union]
    by_cases upper : t ∈ H.image (fun x => x/(q+1))
    · exact Or.inr upper
    by_cases endpt : t ∈ H.image (fun x => x/q-1)
    · exact Or.inl (Or.inr endpt)
    by_cases lower : t ∈ H.image (fun x => x/q)
    · exact Or.inl (Or.inl (Or.inr lower))
    refine Or.inl (Or.inl (Or.inl ?_))
    rw [survivors,mem_filter]
    refine ⟨ht,?_,?_⟩
    · intro x hx
      obtain ⟨xl,xr⟩ := mem_Icc.mp hx
      by_contra miss
      have hole : x ∈ H := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩
      have lb : t ≤ x/q := (Nat.le_div_iff_mul_le qp).mpr (by
        rw [Nat.mul_comm]; exact xl)
      have ub : x/q < t+2 := (Nat.div_lt_iff_lt_mul qp).mpr (by
        rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ]; omega)
      by_cases h : x/q = t
      · exact lower (mem_image.mpr ⟨x,hole,h⟩)
      · exact endpt (mem_image.mpr ⟨x,hole,by omega⟩)
    · intro x hx
      obtain ⟨xl,xr⟩ := mem_Icc.mp hx
      by_contra miss
      have hole : x ∈ H := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩
      have lb : t ≤ x/(q+1) := (Nat.le_div_iff_mul_le qp').mpr (by
        rw [Nat.mul_comm]; omega)
      have ub : x/(q+1) < t+1 := (Nat.div_lt_iff_lt_mul qp').mpr (by
        rw [Nat.mul_comm, Nat.mul_succ]; omega)
      exact upper (mem_image.mpr ⟨x,hole,by omega⟩)
  have bound : (targets a b q).card ≤
      (survivors S m a b q).card + H.card + H.card + H.card :=
    (card_le_card cover).trans
      ((card_union_le _ _).trans <| Nat.add_le_add
        ((card_union_le _ _).trans <| Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
          card_image_le) card_image_le)
  rw [targets,Nat.card_Icc] at bound
  unfold H at bound
  omega

#print axioms survivor_count
end Credit357
