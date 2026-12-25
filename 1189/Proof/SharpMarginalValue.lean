import SharpMarginalLocal
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {S V : Type} [Fintype S] [Fintype V] {N : ℕ}

namespace Local
variable (A : Local S V N)

def marginal (v : V) : ℚ := (∑ s, A.prob s v) / Fintype.card S

theorem special_exact {v : V} (hv : v ∈ A.special) :
    A.marginal v = 1 / N := by
  obtain ⟨s,hs,he⟩ := (mem_filter.mp hv).2
  unfold marginal
  rw [sum_eq_single_of_mem s (mem_univ _),A.full s hs]
  · simp [prob,offered,hs,he]
  · intro t _ ne
    have nt : ¬ A.eligible t := fun h => ne (A.unique _ _ h hs)
    simp [prob,offered,nt,hv]

theorem strict {v : V} (hv : v ∉ A.special) :
    A.marginal v ≤ 3/4 * (1 / N) := by
  have hn : 0 < (N:ℚ) := Nat.cast_pos.mpr A.pos
  have nz : 0 < (Fintype.card S : ℚ) := Nat.cast_pos.mpr A.slots
  have non : 0 ≤ 1 / (N:ℚ) := div_nonneg zero_le_one hn.le
  apply (div_le_iff₀ nz).mpr
  by_cases e : ∃ t, A.eligible t
  · obtain ⟨t,ht⟩ := e
    calc
      _ ≤ ∑ s : S, ((1/4:ℚ)*(1/N) + if s = t then 1/2 else 0) := by
        apply sum_le_sum
        intro s _
        by_cases hs : s = t
        · subst s
          rw [if_pos rfl]
          exact (A.on_cap t ht hv).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) non))
        · rw [if_neg hs,add_zero]
          exact A.off_cap s (fun h => hs (A.unique _ _ h ht)) v
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,A.full t ht]
        simp only [sum_ite_eq',mem_univ,if_true]
        rw [mul_assoc (3/4:ℚ),mul_left_comm (N:ℚ),mul_one_div_cancel hn.ne',one_div_mul_cancel hn.ne']
        norm_num
  · calc
      _ ≤ ∑ _s : S, (3/4:ℚ)*(1/N) := by
        apply sum_le_sum
        intro s _
        exact (A.off_cap s (fun h => e ⟨s,h⟩) v).trans
          (mul_le_mul_of_nonneg_right (by norm_num) non)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mul_comm (Fintype.card S : ℚ)]

theorem upper (v : V) : A.marginal v ≤ 1 / N := by
  by_cases h : v ∈ A.special
  · exact (A.special_exact h).le
  · exact (A.strict h).trans (mul_le_of_le_one_left
      (div_nonneg zero_le_one (Nat.cast_nonneg _)) (by norm_num))

theorem damage (h : ∀ s, A.eligible s → 2 ≤ (A.free s).card) (v : V) :
    A.marginal v ≤ 3/4 * (1 / N) := by
  apply A.strict
  intro hv
  obtain ⟨s,hs,e⟩ := (mem_filter.mp hv).2
  have n := h s hs
  simp [e] at n

theorem unused (h : ∀ s, ¬ A.eligible s) (v : V) :
    A.marginal v ≤ 3/4 * (1 / N) :=
  A.damage (fun s hs => (h s hs).elim) v

#print axioms upper
#print axioms damage
end Local
end E1189.SharpMarginal
