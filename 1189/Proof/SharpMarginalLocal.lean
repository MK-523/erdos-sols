import SharpMoment
/-! # Medium-prime conditional choice after exposing a selector

A slot means one of the selectors actually sampled. A medium prime is eligible
at at most one such slot. An ineligible prime can afford to exclude the
designated singleton of its eligible slot, if present.
-/
noncomputable section
namespace E1189.SharpMarginal
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {S V : Type} [Fintype S] [Fintype V] {N : ℕ}

structure Local (S V : Type) [Fintype S] (N : ℕ) where
  eligible : S → Prop
  free : S → Finset V
  pos : 0 < N
  slots : 0 < Fintype.card S
  unique : ∀ s t, eligible s → eligible t → s = t
  full : ∀ s, eligible s → Fintype.card S = N
  enough : ∀ s, eligible s → 1 ≤ (free s).card
  spare : ∀ s, ¬eligible s → 4*N+1 ≤ (free s).card

namespace Local
variable (A : Local S V N)

/-- A singleton at the unique eligible slot must never hit off that slot. -/
def special := univ.filter fun v : V => ∃ s, A.eligible s ∧ A.free s = {v}

def offered (s : S) := if A.eligible s then A.free s else A.free s \ A.special

def prob (s : S) (v : V) : ℚ :=
  if v ∈ A.offered s then 1 / ((A.offered s).card : ℚ) else 0

theorem atMostOne : A.special.card ≤ 1 := by
  rw [card_le_one]
  intro v hv u hu
  obtain ⟨s,hs,hv⟩ := (mem_filter.mp hv).2
  obtain ⟨t,ht,hu⟩ := (mem_filter.mp hu).2
  have h := A.unique s t hs ht
  subst t
  exact singleton_inj.mp (hv.symm.trans hu)

theorem spare_offered (s : S) (ns : ¬ A.eligible s) : 4*N ≤ (A.offered s).card := by
  rw [offered,if_neg ns]
  have := A.spare s ns
  have := A.atMostOne
  have e : (A.free s).card ≤ (A.free s \ A.special).card + A.special.card := card_le_card_sdiff_add_card
  omega

theorem offered_pos (s : S) : 0 < (A.offered s).card := by
  by_cases hs : A.eligible s
  · rw [offered,if_pos hs]
    exact A.enough s hs
  · have := A.pos
    have := A.spare_offered s hs
    omega

theorem in_free {s : S} {v : V} (h : 0 < A.prob s v) : v ∈ A.free s := by
  have he : v ∈ A.offered s := by
    by_contra hn
    simp [prob,hn] at h
  unfold offered at he
  split at he
  · exact he
  · exact (mem_sdiff.mp he).1

theorem prob_nn (s : S) (v : V) : 0 ≤ A.prob s v := by
  unfold prob
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem prob_sum (s : S) : ∑ v, A.prob s v = 1 := by
  simp only [prob,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_self (Nat.cast_pos.mpr (A.offered_pos s)).ne'

theorem off_cap (s : S) (ns : ¬ A.eligible s) (v : V) :
    A.prob s v ≤ (1/4:ℚ) * (1/N) := by
  have hn : 0 < (N:ℚ) := Nat.cast_pos.mpr A.pos
  unfold prob
  rw [div_mul_div_comm,one_mul]
  split
  · have h : 4*(N:ℚ) ≤ (A.offered s).card := by exact_mod_cast A.spare_offered s ns
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr (A.offered_pos s)) (mul_pos (by norm_num) hn)).mpr
    simpa using h
  · exact div_nonneg zero_le_one (mul_nonneg (by norm_num) hn.le)

theorem on_cap (s : S) (hs : A.eligible s) {v : V} (hv : v ∉ A.special) :
    A.prob s v ≤ 1/2 := by
  unfold prob
  rw [offered,if_pos hs]
  split
  · next hit =>
    have k : 2 ≤ (A.free s).card := by
      by_contra! ht
      have eq := card_eq_one.mp (show (A.free s).card = 1 from
        le_antisymm (by omega) (A.enough s hs))
      obtain ⟨u,hu⟩ := eq
      rw [hu,mem_singleton] at hit
      exact hv (mem_filter.mpr ⟨mem_univ _,s,hs,by rw [hit,hu]⟩)
    have l : (2:ℚ) ≤ (A.free s).card := by exact_mod_cast k
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  · norm_num

#print axioms prob_sum
#print axioms on_cap
end Local
end E1189.SharpMarginal
