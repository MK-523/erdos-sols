import PackedStripe
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {N b s i j w k t x y r : ℕ}

def ones (N : ℕ) := 2^N - 1
def rev (N w : ℕ) := ones N ^^^ w

def someOf (k : ℕ) (f : Fin k → ℕ) := (List.ofFn f).foldr (· ||| ·) 0
def allOf (N k : ℕ) (f : Fin k → ℕ) := rev N (someOf k (fun i => rev N (f i)))

theorem ones_spec (lt : j < N) : (ones N).testBit j = true := by
  simp [ones,Nat.testBit_two_pow_sub_one,lt]

theorem rev_spec (lt : j < N) : (rev N w).testBit j = true ↔ ¬ w.testBit j = true := by
  simp [rev,Nat.testBit_xor,ones_spec lt]

theorem fold_spec (a : List ℕ) :
    (a.foldr (· ||| ·) 0).testBit j = true ↔ ∃ w ∈ a, w.testBit j = true := by
  induction a with
  | nil => simp
  | cons w a ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    grind

theorem some_spec (f : Fin k → ℕ) :
    (someOf k f).testBit j = true ↔ ∃ i : Fin k, (f i).testBit j = true := by
  rw [someOf,fold_spec]
  simp only [List.mem_ofFn]
  grind

theorem all_spec (lt : j < N) (f : Fin k → ℕ) :
    (allOf N k f).testBit j = true ↔ ∀ i : Fin k, (f i).testBit j = true := by
  simp only [allOf,rev_spec lt,some_spec,not_exists,not_not]

theorem band_spec : (x &&& y).testBit j = true ↔ x.testBit j = true ∧ y.testBit j = true := by
  simp [Nat.testBit_and]

theorem bxor_spec : (x ^^^ y).testBit j = true ↔ x.testBit j ≠ y.testBit j := by
  rw [Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

theorem stride (lt : j < N) (hs : 0 < s) :
    (stripe N 2 s 1).testBit j = true ↔ j / s % 2 = 1 :=
  stripe_spec hs (by decide) (by decide) lt

#print axioms all_spec
end E1189.Packed
