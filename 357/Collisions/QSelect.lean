import QFibers
import QWindows

namespace Credit357
open Finset

/-- The selected divisors give positive integer quotients. Subtracting one
places them in a range of size exactly `n/H`. -/
theorem quotient_bound_exact {S : ℕ → ℕ} {m n H K : ℕ} (A : Finset ℕ) (hp : 0 < H)
    (sub : ∀ x ∈ A, 0 < x ∧ x ≤ n)
    (good : ∀ x ∈ A, ∃ d : ℕ, H ≤ d ∧ d ≤ K ∧ d%2=1 ∧ d ∣ x)
    (real : ∀ x ∈ A, ∀ d : ℕ, H ≤ d → d ≤ K → d%2=1 → realizes S m x d) :
    A.card^2 ≤ (n/H)*(A.card+(collisions S m).card) := by
  let d : ℕ → ℕ := fun x => if h : x ∈ A then Classical.choose (good x h) else 1
  have spec (x : ℕ) (hx : x ∈ A) :
      H ≤ d x ∧ d x ≤ K ∧ d x%2=1 ∧ d x ∣ x := by
    simp only [d, dif_pos hx]
    exact Classical.choose_spec (good x hx)
  have dp (x : ℕ) (hx : x ∈ A) : 0 < d x := hp.trans_le (spec x hx).1
  have dvd (x : ℕ) (hx : x ∈ A) : d x ∣ x := (spec x hx).2.2.2
  have positive (x : ℕ) (hx : x ∈ A) : 0 < x / d x :=
    Nat.div_pos (Nat.le_of_dvd (sub x hx).1 (dvd x hx)) (dp x hx)
  have cap (x : ℕ) (hx : x ∈ A) : x / d x - 1 < n/H := by
    have high : x / d x ≤ n/H := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      calc
        _ ≤ x / d x * d x := Nat.mul_le_mul_left _ (spec x hx).1
        _ = x := Nat.div_mul_cancel (dvd x hx)
        _ ≤ n := (sub x hx).2
    have := positive x hx
    omega
  have windows (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      realizes S m x (d y) := by
    obtain ⟨lo,hi,odd,_⟩ := spec y hy
    exact real x hx (d y) lo hi odd
  have pairs : qPairs A (fun x => x / d x - 1) ⊆ qPairs A (fun x => x / d x) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,ne,eq⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have px := positive x hx
    have py := positive y hy
    change x / d x - 1 = y / d y - 1 at eq
    exact mem_filter.mpr ⟨hxy,ne,show x / d x = y / d y by omega⟩
  have charged := window_pairs A d (fun x hx => (sub x hx).1) dp dvd windows
  exact (quotient_cs A (fun x => x / d x - 1) (n/H) cap).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((card_le_card pairs).trans charged) _))

theorem quotient_bound {S : ℕ → ℕ} {m n H K : ℕ} (A : Finset ℕ) (hp : 0 < H)
    (sub : ∀ x ∈ A, 0 < x ∧ x ≤ n)
    (good : ∀ x ∈ A, ∃ d : ℕ, H ≤ d ∧ d ≤ K ∧ d%2=1 ∧ d ∣ x)
    (real : ∀ x ∈ A, ∀ d : ℕ, H ≤ d → d ≤ K → d%2=1 → realizes S m x d) :
    A.card^2 ≤ (n/H+1)*(A.card+(collisions S m).card) :=
  (quotient_bound_exact A hp sub good real).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms quotient_bound_exact
#print axioms quotient_bound
end Credit357
