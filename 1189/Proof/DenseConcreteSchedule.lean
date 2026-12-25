import DenseConcreteLocal
import BaseDensePlanCost
import SharpReduction

/-! # From physical rows for an arbitrary schedule to the entire interval -/
noncomputable section
namespace E1189.Dense.Concrete
open Filter Finset SharpTail FactorialSieve
open scoped Classical
set_option maxHeartbeats 3200000

def Physical := ∀ {t b x : ℕ} {s : Scale t} {m : Partition s b x}
    {P₀ : Finset ℕ} {n : Row m → ℕ} (v : Wiring m) (_a : Data m v.E P₀ n),
    Numeric.threshold s (K₀ s) ≤ b → BaseDense.scale s.d s.r ≤ b →
    Nonempty (Sharp.Rows x (SharpFill.actual (Dense.rows m) (v.overhead (family s))
      (positions s b) (copies m) n))

theorem dense_from_rows (r : Physical) : Sharp.DenseRows := by
  intro ε he _
  obtain ⟨t,ht⟩ := exists_nat_gt (max (26/ε) 2)
  obtain ⟨l,hi⟩ := max_lt_iff.mp ht
  have gt : 2 < t := by exact_mod_cast hi
  have tp : (0:ℝ)<t := by positivity
  have rate : 26/(t:ℝ) ≤ ε := by
    rw [div_le_iff₀ tp,mul_comm]
    exact ((div_lt_iff₀ he).mp l).le
  obtain ⟨s⟩ := scales gt.le
  let L := max (Numeric.threshold s (K₀ s)) (BaseDense.scale s.d s.r)
  filter_upwards [s.eventually_base (max L (Dense.threshold s)),
    eventually_ge_atTop (smoothThreshold t)] with x root hx
  obtain ⟨b,big,h⟩ := root
  have ⟨lb,th⟩ := max_le_iff.mp big
  obtain ⟨hb,hs⟩ := max_le_iff.mp lb
  simp only [Dense.threshold,max_le_iff] at th
  obtain ⟨p,_,m₁,m₂⟩ := th
  have := s.bounds
  have := s.floor
  obtain ⟨m,j,hj,pair,_⟩ := medium_pair (x:=x) (d:=s.d) (c:=s.c) (K:=K₀ s)
    (by omega) (by omega) s.tol (Nat.mul_le_mul_left _ (by omega)) m₁ m₂
  obtain ⟨P₀,ha⟩ := card_pos.mp ((Nat.pow_pos h.pos).trans (anchor_count h p))
  obtain ⟨v⟩ := wiring m hb
  let A := v.overhead (family s)
  refine ⟨Row m,rows m,A,positions s b,minimum m P₀,maximum m v.E,copies m,
    copies_pos m,floor_ok m h ha v.E,slots m h v.fine v.E,?_,?_,?_,?_⟩
  · intro w hw step
    have m₁ := step_bound m h hw (lt_of_le_of_lt (Nat.zero_le _) step)
    have m₂ := reserve m h p hj pair P₀ v.E
    omega
  · have c := low_endpoint m h v.fine ha (v.overhead_bound h (family s))
    have lim : (t:ℝ) * SharpFill.actual (rows m) A (positions s b) (copies m) (minimum m P₀)
        ≤ 9*(x:ℝ) := by exact_mod_cast c
    apply le_of_mul_le_mul_left _ tp
    have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp rate) (Nat.cast_nonneg x)
    linarith only [p,lim,Nat.cast_nonneg (α:=ℝ) x]
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left rate _) (Nat.cast_nonneg _)).trans
      ((available_estimate m h hx (v.loss x)).trans
        (Nat.cast_le.mpr (high_endpoint m h A)))
  · intro n hn
    exact r v ⟨h,p,ha,v.u,v.fine,hn⟩ hb hs

#print axioms dense_from_rows
end E1189.Dense.Concrete
