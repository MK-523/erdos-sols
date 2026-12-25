import SharpFillCapacity
import Narrow

/-! # The exact-size bridge for the proposed sharp upper bound

The predicate GridFamilies requires an actual family of valid irreducible
sets for the permitted row allocations. It is an explicit hypothesis.
The results below verify the arithmetic and limiting implications of
that hypothesis, including all intermediate integer sizes.
-/
namespace E1189.SharpFill
open Finset Filter Topology
set_option maxHeartbeats 2200000

def GridAt (x : ℕ) (a ε : ℝ) : Prop :=
  ∃ (ι : Type) (A : Finset ι) (b d : ℕ) (lo hi copies : ι → ℕ),
    (∀ i ∈ A,1 ≤ copies i) ∧
    (∀ i ∈ A,lo i ≤ hi i) ∧
    (∑ i ∈ A,hi i) ≤ d ∧
    (∀ i ∈ A, lo i < hi i → copies i - 1 ≤
      (∑ j ∈ A with copies j = 2,(hi j - lo j)) + 1) ∧
    (actual A b d copies lo : ℝ) ≤ ε*x ∧
    (a-ε)*x ≤ (actual A b d copies hi : ℝ) ∧
    ∀ n : ι → ℕ, (∀ i ∈ A,lo i ≤ n i ∧ n i ≤ hi i) →
      Hit x (actual A b d copies n)

def GridFamilies (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < a/2 → ∀ᶠ x : ℕ in atTop, GridAt x a ε

theorem GridAt.realize {x k : ℕ} {a ε : ℝ} (h : GridAt x a ε)
    (l : ε*(x:ℝ) ≤ k) (u : (k:ℝ) ≤ (a-ε)*x) : Hit x k := by
  obtain ⟨ι,A,b,d,lo,hi,copies,pos,ok,room,cap,low,high,realize⟩ := h
  obtain ⟨n,hn,eq⟩ := exact_size pos ok room cap
    (Nat.cast_le.mp (low.trans l)) (Nat.cast_le.mp (u.trans high))
  rw [←eq]
  exact realize n hn

theorem GridFamilies.full {a : ℝ} (h : GridFamilies a) : FullWindow a :=
  fun ε ep es => (h ε ep es).mono (fun _ hx _ l u => hx.realize l u)

theorem GridFamilies.sharp (h : GridFamilies (1-Real.log 2)) :
    Tendsto (fun k : ℕ => (leastModulus k:ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) :=
  sharp_window_iff.mp h.full

theorem GridFamilies.solver (h : GridFamilies (1-Real.log 2))
    {c : ℝ} (hc : 1/(1-Real.log 2) < c) :
    ∀ᶠ k : ℕ in atTop,
      IsLeast (Largest k) (Narrow.solve k ⌊c*k⌋₊) ∧
      Narrow.solve k ⌊c*k⌋₊ = leastModulus k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.full.upper
    (sub_pos.mpr FactorialSieve.log_two_lt_one) hc)
  refine eventually_atTop.mpr ⟨max 5 K,fun k hk => ?_⟩
  have big : 5 ≤ k := by omega
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have bound : leastModulus k ≤ ⌊c*k⌋₊ :=
    Nat.le_floor ((div_lt_iff₀ pos).mp (hK k (by omega))).le
  have s := Narrow.solve_spec big bound
  exact ⟨s,s.unique (exact_minimum k big)⟩

#print axioms GridFamilies.full
#print axioms GridFamilies.sharp
#print axioms GridFamilies.solver
end E1189.SharpFill
