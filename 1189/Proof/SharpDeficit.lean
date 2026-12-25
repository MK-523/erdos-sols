import SharpRange
import SharpLowerExponent

namespace E1189
open Filter Topology FactorialSieve SharpPool
set_option maxHeartbeats 1400000

def deficit (k : ℕ) := (pool (leastModulus k)).card - k

theorem escapes : Tendsto leastModulus atTop atTop := by
  refine tendsto_atTop.mpr (fun a => ?_)
  refine eventually_atTop.mpr ⟨max a 5,fun k hk => ?_⟩
  have := size_lower (exact_minimum k (by omega)).1
  omega

theorem payment (k : ℕ) (hk : 5 ≤ k) :
    k + deficit k = (pool (leastModulus k)).card := by
  obtain ⟨S,h,c,b⟩ := (exact_minimum k hk).1
  have := Finset.card_le_card ((pool_spec h).mpr b.le)
  unfold deficit
  omega

theorem price_identity (k : ℕ) (hk : 12 ≤ k) :
    leastModulus k = k + 1 + lost (leastModulus k) + deficit k := by
  have := card_exact (x:=leastModulus k)
    (hk.trans (Nat.le_of_lt (size_lower (exact_minimum k (by omega)).1)))
  have := payment k (by omega)
  omega

theorem sharp_iff_sublinear :
    Tendsto (fun k : ℕ => (leastModulus k:ℝ)/k) atTop (𝓝 (1/(1-Real.log 2))) ↔
    Tendsto (fun k : ℕ => (deficit k:ℝ)/k) atTop (𝓝 0) := by
  let a := 1 - Real.log 2
  have nz : a ≠ 0 := (sub_pos.mpr log_two_lt_one).ne'
  have dense := pool_density.comp escapes
  change Tendsto (fun k : ℕ => ((pool (leastModulus k)).card:ℝ) / leastModulus k)
    atTop (𝓝 a) at dense
  have nm (k : ℕ) (hk : 5 ≤ k) : (leastModulus k:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (show 0 < leastModulus k from
      lt_of_lt_of_le (by omega) (size_lower (exact_minimum k hk).1))).ne'
  have np (k : ℕ) (hk : 5 ≤ k) : ((pool (leastModulus k)).card:ℝ) ≠ 0 := by
    rw [← payment k hk]
    exact (Nat.cast_pos.mpr (by omega)).ne'
  have nk (k : ℕ) (hk : 5 ≤ k) : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  constructor
  · intro h
    have lim := (dense.mul h).sub (tendsto_const_nhds (x:=(1:ℝ)))
    change Tendsto _ atTop (𝓝 (a * (1/a) - 1)) at lim
    rw [mul_one_div, div_self nz, sub_self] at lim
    apply lim.congr'
    refine (eventually_ge_atTop 5).mono fun k hk => ?_
    dsimp
    rw [← payment k hk, Nat.cast_add]
    field_simp [nm k hk, nk k hk]
    ring
  · intro h
    have lim := ((tendsto_const_nhds (x:=(1:ℝ))).add h).div dense nz
    rw [add_zero] at lim
    apply lim.congr'
    refine (eventually_ge_atTop 5).mono fun k hk => ?_
    dsimp
    field_simp [nm k hk, nk k hk, np k hk]
    rw [← payment k hk,Nat.cast_add]

#print axioms sharp_iff_sublinear
#print axioms price_identity
end E1189
