import RepairDef

/-! Each ready code specifies an upper interval of five integers.
The ordinary and repaired codes give disjoint intervals. -/
namespace Credit357
open Finset
set_option maxHeartbeats 1000000

variable {S : ℕ → ℕ} {m n c d : ℕ}

private lemma ready_code (large : 300 ≤ n) (a : Ready S m n c) :
    ∃ t, n/10+2 ≤ t ∧ t ≤ n/9-1 ∧
      ((c = 6*t+5 ∧ ∀ x ∈ Icc (5*t) (5*t+5), x ∈ values S m) ∨
       (c = 6*t+2 ∧ 5*t ∉ values S m)) := by
  obtain ⟨t,ht,r,high⟩ := a
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  refine ⟨t,lo,hi,?_⟩
  rcases r with ⟨_,h⟩ | h | ⟨e,no,_⟩
  · rcases h with h | h | h <;> omega
  · exact Or.inl h
  · exact Or.inr ⟨e,no⟩

theorem ready_high (large : 300 ≤ n) (a : Ready S m n c) :
    5*n < 9*(c-4) ∧ c ≤ 2*n/3 ∧ n/2 < c-4 := by
  obtain ⟨t,lo,hi,r⟩ := ready_code large a
  rcases r with ⟨e,_⟩ | ⟨e,_⟩ <;> omega

theorem ready_separate (large : 300 ≤ n) (a : Ready S m n c) (b : Ready S m n d)
    (lt : c < d) : c < d-4 := by
  obtain ⟨s,_,_,r⟩ := ready_code large a
  obtain ⟨t,_,_,q⟩ := ready_code large b
  rcases r with ⟨e,hs⟩ | ⟨e,hs⟩ <;> rcases q with ⟨f,ht⟩ | ⟨f,ht⟩
  · omega
  · by_contra! close
    exact ht (hs (5*t) (mem_Icc.mpr (by omega)))
  · by_contra! close
    exact hs (ht (5*s) (mem_Icc.mpr (by omega)))
  · omega

#print axioms ready_high
#print axioms ready_separate
end Credit357
