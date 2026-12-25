import SharpFillRange

/-! # Reduction to a capacity inequality for variable families of rows

The net increments are after subtracting replaced positions. An arbitrary
integer interval also has a trivial one-type model. The useful direction
is to obtain the whole interval without separately treating each k.
-/
namespace E1189.SharpFill
open Finset Filter Topology
set_option maxHeartbeats 2000000

def Hit (x k : ℕ) : Prop :=
  ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ ∀ d ∈ S, d ≤ x

def Supplied (x L U : ℕ) : Prop :=
  ∃ (ι : Type) (A : Finset ι) (b : ℕ) (lo hi w : ι → ℕ),
    (∀ i ∈ A,lo i ≤ hi i) ∧
    (∀ i ∈ A,lo i < hi i → w i ≤ reserve A w lo hi + 1) ∧
    b + value A w lo ≤ L ∧ U ≤ b + value A w hi ∧
    ∀ n : ι → ℕ, (∀ i ∈ A,lo i ≤ n i ∧ n i ≤ hi i) →
      Hit x (b + value A w n)

theorem Supplied.cover {x L U : ℕ} (h : Supplied x L U) :
    ∀ k : ℕ, L ≤ k → k ≤ U → Hit x k := by
  obtain ⟨ι,A,b,lo,hi,w,ok,cap,low,high,realize⟩ := h
  intro k kl ku
  obtain ⟨n,hn,eq⟩ := interpolate ok cap (low.trans kl) (ku.trans high)
  rw [←eq]
  exact realize n hn

theorem supplied_of_cover {x L U : ℕ} (hlu : L ≤ U)
    (h : ∀ k : ℕ,L ≤ k → k ≤ U → Hit x k) : Supplied x L U := by
  refine ⟨Unit,{()},0,fun _ => L,fun _ => U,fun _ => 1,fun _ _ => hlu,
    fun _ _ _ => Nat.succ_pos _,?_,?_,?_⟩
  · simp [value]
  · simp [value]
  · intro n hn
    obtain ⟨l,u⟩ := hn () (mem_singleton_self _)
    simpa [value] using h (n ()) l u

def DenseCapacity (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < a/2 →
    ∀ᶠ x : ℕ in atTop, Supplied x ⌈ε*(x:ℝ)⌉₊ ⌊(a-ε)*(x:ℝ)⌋₊

theorem window_iff_capacity (a : ℝ) : FullWindow a ↔ DenseCapacity a := by
  constructor
  · intro h ε ep es
    have den : 0 < a-2*ε := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / (a-2*ε))
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h ε ep es)
    refine eventually_atTop.mpr ⟨max N K,fun x hx => ?_⟩
    have n : (N:ℝ) ≤ x := by exact_mod_cast (show N ≤ x by omega)
    have gap := (div_lt_iff₀ den).mp (hN.trans_le n)
    have ad : 0 ≤ (a-ε)*(x:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have ex := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε*(x:ℝ))
    apply supplied_of_cover
    · exact Nat.le_floor (by linarith only [ex,gap])
    · intro k l u
      exact hK x (by omega) k (Nat.ceil_le.mp l)
        ((Nat.cast_le.mpr u).trans (Nat.floor_le ad))
  · intro h ε ep es
    exact (h ε ep es).mono (fun x hx k l u =>
      hx.cover k (Nat.ceil_le.mpr l) (Nat.le_floor u))

theorem sharp_iff_capacity :
    Tendsto (fun k : ℕ => (leastModulus k:ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) ↔
      DenseCapacity (1-Real.log 2) :=
  sharp_window_iff.symm.trans (window_iff_capacity _)

#print axioms Supplied.cover
#print axioms sharp_iff_capacity
end E1189.SharpFill
