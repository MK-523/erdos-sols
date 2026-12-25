import Upper
namespace E1189.Zones
open Finset

def B : Finset ℕ := {3,4,6,8}
def T : Finset ℕ := {9,18,36}
def F : Finset ℕ := {5,10,15,20,30,40}
def U : Finset ℕ := B ∪ T ∪ F ∪ {24,45}

def gap (a b c d : ℕ) : Finset ℕ :=
  (range 24).filter fun x => x%3 ≠ a ∧ x%4 ≠ b ∧ x%6 ≠ c ∧ x%8 ≠ d

/-- At most one residue modulo six contains two or more points. -/
def narrow (V : Finset ℕ) : Bool :=
  decide (((range 6).filter fun r => 2 ≤ (V.filter fun x => x%6 = r).card).card ≤ 1)

/-- e=0 means no missing member of the six-element block. -/
def score (e a b c x : ℕ) : ℕ :=
  (if e ≠ 5 then 1 else 0) +
  (if e ≠ 10 ∧ x%2 = a then 1 else 0) +
  (if e ≠ 15 ∧ x%3 = 0 then 1 else 0) +
  (if e ≠ 20 ∧ x%4 = b then 1 else 0) +
  (if e ≠ 30 ∧ x%6 = c then 1 else 0) +
  (if e ≠ 40 ∧ x%8 = 0 then 1 else 0)

def fullZone (e a b c r : ℕ) : Finset ℕ :=
  (range 24).filter fun x => x%12 = r ∨ 5 ≤ score e a b c x ∨
    (x%6 = r%6 ∧ 4 ≤ score e a b c x)

def partialZone (e a b c r m : ℕ) : Finset ℕ :=
  (range 24).filter fun x => 5 ≤ score e a b c x ∨
    (x%m = r ∧ 4 ≤ score e a b c x)

def splitZone (a b c r : ℕ) : Finset ℕ :=
  (range 24).filter fun x => x%12 = r ∨ 5 ≤ score 0 a b c x

set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem certB : ∀ a ∈ range 4, ∀ b ∈ range 5, ∀ c ∈ range 7, ∀ d ∈ range 9,
    (gap a b c d).card ≤ 6 →
    (gap a b c d).card = 6 ∧ a < 3 ∧ b < 4 ∧ c < 6 ∧ d < 8 ∧
      narrow (gap a b c d) = true := by decide +kernel

theorem certFull : ∀ e ∈ insert 0 F, ∀ a ∈ range 2, ∀ b ∈ range 4, ∀ c ∈ range 6,
    ∀ r ∈ range 12, 5 ≤ (fullZone e a b c r).card →
      (fullZone e a b c r).card = 5 ∧ e = 0 := by decide +kernel

theorem certPartial : ∀ e ∈ insert 0 F, ∀ a ∈ range 2, ∀ b ∈ range 4, ∀ c ∈ range 6,
    ∀ r ∈ range 3, 5 ≤ (partialZone e a b c r 3).card →
      (partialZone e a b c r 3).card = 5 ∧ e = 0 := by decide +kernel

theorem certMiss : ∀ a ∈ range 2, ∀ b ∈ range 4, ∀ c ∈ range 6,
    ∀ r ∈ range 6, (partialZone 0 a b c r 6).card < 5 := by decide +kernel

theorem certSplit : ∀ a ∈ range 2, ∀ b ∈ range 4, ∀ c ∈ range 6,
    ∀ r ∈ range 12, 5 ≤ (splitZone a b c r).card →
      (splitZone a b c r).card = 5 ∧ narrow (splitZone a b c r) = false := by
  decide +kernel

end E1189.Zones
