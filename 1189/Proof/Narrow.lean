import LowerNextGain

/-! # Exact binary search with arithmetic elimination
The lower test only uses prime powers. The expensive step tests all
residue assignments again after each deletion, as in Exact.lean.
-/
namespace E1189.Narrow
open Finset SharpPool
set_option maxHeartbeats 2000000
variable {k x a b n : ℕ}

def candidates (x : ℕ) : Finset ℕ := if 12 ≤ x then fast x else pool x

theorem candidates_eq (x : ℕ) : candidates x = pool x := by
  unfold candidates
  split
  · exact (pool_formula (by assumption)).symm
  · rfl

def cutoff (k x : ℕ) : Bool :=
  if 26 ≤ k ∧ x < k + 4 + lost x then false else
    let P := candidates x
    if P.card < k then false else
      decide (∃ S ∈ P.powersetCard k, testAt (elems P) S = true)

theorem cutoff_spec (hk : 5 ≤ k) :
    cutoff k x = true ↔ leastModulus k ≤ x := by
  have hs := exact_minimum k hk
  unfold cutoff
  split
  · rename_i h
    simp only [Bool.false_eq_true,false_iff]
    intro hx
    exact Nat.not_lt.mpr (SharpPool.lower h.1 hs.1 hx) h.2
  · rw [candidates_eq]
    change feasible k x = true ↔ _
    rw [feasible_spec]
    exact ⟨fun ⟨_,hv,le⟩ => (hs.2 hv).trans le, fun h => ⟨_,hs.1,h⟩⟩

def bisect (test : ℕ → Bool) (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => if b ≤ a then a else
    let m := (a+b)/2
    if test m then bisect test a m n else bisect test (m+1) b n

theorem bisect_eq {test : ℕ → Bool} (spec : ∀ y, test y = true ↔ x ≤ y)
    (lo : a ≤ x) (hi : x ≤ b) (span : b-a < 2^n) :
    bisect test a b n = x := by
  induction n generalizing a b with
  | zero => rw [pow_zero] at span; simp only [bisect]; omega
  | succ n ih =>
    rw [pow_succ] at span
    rw [bisect]
    split
    · omega
    dsimp only
    split
    · rename_i pos
      exact ih lo ((spec _).mp pos) (by omega)
    · rename_i neg
      have := mt (spec _).mpr neg
      exact ih (by omega) hi (by omega)

def solve (k b : ℕ) : ℕ :=
  bisect (cutoff k) (k+1) b (Nat.log 2 (b-(k+1))+1)

theorem solve_spec (hk : 5 ≤ k) (ub : leastModulus k ≤ b) :
    IsLeast (Largest k) (solve k b) := by
  have exactm := exact_minimum k hk
  have h : solve k b = leastModulus k :=
    bisect_eq (fun _ => cutoff_spec hk) (size_lower exactm.1) ub
      (Nat.lt_pow_succ_log_self (by decide) _)
  rw [h]
  exact exactm

def ceiling (k : ℕ) := if cutoff k (14*k) then 14*k else cap k

def answer (k : ℕ) := solve k (ceiling k)

theorem answer_spec (hk : 5 ≤ k) : IsLeast (Largest k) (answer k) := by
  apply solve_spec hk
  rw [ceiling]
  split
  · exact (cutoff_spec hk).mp (by assumption)
  obtain ⟨S,hs,hc,hb⟩ := witness k hk
  exact ((exact_minimum k hk).2 ⟨S,hs,hc,rfl⟩).trans hb

#print axioms answer_spec
end E1189.Narrow
