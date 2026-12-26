import Bands

namespace Credit357
open Finset

def candidates (n : ℕ) := Icc (n/10+2) (n/9-1)

def interior (S : ℕ → ℕ) (m t : ℕ) : Prop :=
  ∀ x ∈ Icc (5*t+1) (5*t+4), x ∈ values S m

/-- A hole assigned to a candidate, or a code given by the right endpoint
of an upper run whose corresponding lower run is ready. -/
def Route (S : ℕ → ℕ) (m t z : ℕ) : Prop :=
  (z ∉ values S m ∧
    ((5*t < z ∧ z < 5*t+5) ∨
      (z = 5*t ∧ ¬ interior S m (t-1)) ∨
      (z = 5*t+5 ∧ interior S m t))) ∨
  (z = 6*t+5 ∧ ∀ x ∈ Icc (5*t) (5*t+5), x ∈ values S m) ∨
  (z = 6*t+2 ∧ 5*t ∉ values S m ∧
    ∀ x ∈ Icc (5*t-3) (5*t+3), x ≠ 5*t → x ∈ values S m)

def Ready (S : ℕ → ℕ) (m n c : ℕ) : Prop :=
  ∃ t ∈ candidates n, Route S m t c ∧ 5*n < 9*c

def Clear (S : ℕ → ℕ) (m c : ℕ) : Prop :=
  ∀ x ∈ Icc (c-4) c, x ∈ values S m

noncomputable def goodCodes (S : ℕ → ℕ) (m n : ℕ) : Finset ℕ := by
  classical
  exact (Icc (n/2+1) (2*n/3)).filter (fun c => Ready S m n c ∧ Clear S m c)
end Credit357
