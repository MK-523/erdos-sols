import TenCore

/-! Coprimality for the enlarged medium prime set. -/
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u : ℕ}

private def coord (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) :
    (form a R t).Index → Aux ⊕ Mid u ⊕ Big u
  | .inl i => .inl (.inl i)
  | .inr (.inl ij) => .inl (.inr (.inl ij))
  | .inr (.inr (.inl none)) => .inl (.inr (.inr ()))
  | .inr (.inr (.inl (some q))) => .inr (.inl q)
  | .inr (.inr (.inr p)) => .inr (.inr p)

private def valueAt (a : Choice u) : Aux ⊕ Mid u ⊕ Big u → ℕ
  | .inl i => a.f i
  | .inr (.inl q) => q.val
  | .inr (.inr p) => p.val

private theorem coordInj (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) :
    Function.Injective (coord a R t) := by
  rintro (i|j|(_|b)|p) (k|l|(_|c)|q) h <;> simp [coord] at * <;> assumption

private theorem widthEq (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ)
    (j : (form a R t).Index) :
    (form a R t).width j = valueAt a (coord a R t j) := by
  rcases j with i|j|(_|b)|p <;> rfl

theorem widthPrime (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ)
    (i : (form a R t).Index) : Nat.Prime ((form a R t).width i) := by
  rw [widthEq a R t i]
  rcases coord a R t i with x|q|p
  · exact a.prime x
  · exact (q_range q).1
  · exact (prime_range h p).1

theorem cop (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ)
    (i j : (form a R t).Index) (ne : i ≠ j) :
    ((form a R t).width i).Coprime ((form a R t).width j) := by
  rw [Nat.coprime_primes (widthPrime h a R t i) (widthPrime h a R t j),
      widthEq a R t i,widthEq a R t j]
  have sm (x : Aux) (q : Mid u) : a.f x < q.val :=
    ((a.small x).trans (Nat.pow_le_pow_right h.pos (show 60 ≤ 600 by decide))).trans_lt
      (q_range q).2.1
  have sb (x : Aux) (p : Big u) : a.f x < p.val :=
    ((a.small x).trans (Nat.pow_le_pow_right h.pos (show 60 ≤ 802 by decide))).trans_lt
      (prime_range h p).2.1
  have mb (q : Mid u) (p : Big u) : q.val < p.val :=
    ((q_range q).2.2.trans (Nat.pow_le_pow_right h.pos (show 800 ≤ 802 by decide))).trans_lt
      (prime_range h p).2.1
  intro same
  apply ne
  apply coordInj a R t
  revert same
  rcases coord a R t i with x|q|p <;> rcases coord a R t j with y|r|w
  · exact fun eq => congrArg _ (a.f.injective eq)
  · exact fun eq => ((sm x r).ne eq).elim
  · exact fun eq => ((sb x w).ne eq).elim
  · exact fun eq => ((sm y q).ne eq.symm).elim
  · exact fun eq => congrArg Sum.inr (congrArg Sum.inl (Subtype.ext eq))
  · exact fun eq => ((mb q w).ne eq).elim
  · exact fun eq => ((sb y p).ne eq.symm).elim
  · exact fun eq => ((mb r p).ne eq.symm).elim
  · exact fun eq => congrArg Sum.inr (congrArg Sum.inr (Subtype.ext eq))

theorem apart (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) :
    ∀ n ∈ WideBase.ns a.E (u^600), ∀ j, n.Coprime ((form a R t).width j) := by
  intro n hn j
  obtain ⟨pr,le,ne⟩ := WideBase.mem_ns.mp hn
  rw [Nat.coprime_primes pr (widthPrime h a R t j),widthEq a R t j]
  rcases coord a R t j with i|q|p
  · exact fun e => ne (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  · exact (le.trans_lt (q_range q).2.1).ne
  · exact ((le.trans (Nat.pow_le_pow_right h.pos (show 600 ≤ 802 by decide))).trans_lt
      (prime_range h p).2.1).ne

#print axioms widthPrime
#print axioms cop
#print axioms apart
end E1189.Ten
