import DenseCost

/-! # Uniform numerical interpolation with one set of fixed parameters -/
noncomputable section
namespace E1189.Dense
open Filter Finset SharpTail FactorialSieve SharpFill
open scoped Classical
set_option maxHeartbeats 2300000
variable {t b x u k v C : ℕ} {s : Scale t} {P P₀ E : Finset ℕ}
variable (m : Partition s b x)

theorem slots (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u) (E : Finset ℕ) :
    (∑ w ∈ rows m,maximum m E w) ≤ positions s b := by
  rw [rows,sum_product]
  exact sum_le_sum fun _ hp => (spaces m h f E hp).le

theorem low_endpoint (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u)
    (ha : P₀ ∈ anchor s b) (fixed : t*v ≤ C*x) :
    t * actual (rows m) v (positions s b) (copies m) (minimum m P₀) ≤ (C+2)*x := by
  have pc := positions_cost h
  have iv := initial_cost m h f ha
  unfold actual
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.mul_sub]
  omega

theorem high_endpoint (h : s.At b x) (v : ℕ) :
    (available s m E).card ≤ actual (rows m) v (positions s b) (copies m) (maximum m E) := by
  rw [actual,high_eq]
  exact (count_capacity m h E).trans (Nat.le_add_left _ _)

def Schedule (E P₀ : Finset ℕ) (v k : ℕ) :=
  ∃ n : Row m → ℕ, (∀ w ∈ rows m, minimum m P₀ w ≤ n w ∧ n w ≤ maximum m E w) ∧
    actual (rows m) v (positions s b) (copies m) n = k

theorem schedule_interval (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u)
    (hb : primeThreshold s.r ≤ b) (ha : P₀ ∈ anchor s b)
    {j : m.ι} (hj : j ∈ m.I) (pair : (m.G j).card = 2)
    (fixed : t*v ≤ C*x) (low : (C+2)*x ≤ t*k)
    (high : k ≤ (available s m E).card) : Schedule m E P₀ v k := by
  refine exact_size (copies_pos m) (floor_ok m h ha E) (slots m h f E) ?_ ?_
    (high.trans (high_endpoint m h v))
  · intro w hw step
    have m₁ := step_bound m h hw (lt_of_le_of_lt (Nat.zero_le _) step)
    have m₂ := Dense.reserve m h hb hj pair P₀ E
    omega
  · exact Nat.le_of_mul_le_mul_left ((low_endpoint m h f ha fixed).trans low)
      (by have := s.tol;omega)

/-- The fixed data include a medium group of exactly two primes and an
initial participating large tuple. The conclusion treats every allowed
choice of auxiliary primes and every sufficiently small fixed overhead. -/
def Numerical (s : Scale t) (b x C : ℕ) (ε : ℝ) (m : Partition s b x)
    (P₀ : Finset ℕ) :=
  ∀ (E : Finset ℕ) (v : ℕ), Budget t x (touched x E) → t*v ≤ C*x →
    ∀ k : ℕ, ε*x ≤ k → (k:ℝ) ≤ (1-Real.log 2-ε)*x → Schedule m E P₀ v k

theorem interpolate_window {ε : ℝ} (e1 : 26/(t:ℝ) ≤ ε) (e2 : (C+2:ℝ)/t ≤ ε)
    (h : s.At b x) (f : Aux.Fine s.r s.c t (K₀ s) b u)
    (hx : smoothThreshold t ≤ x) (hb : primeThreshold s.r ≤ b) (ha : P₀ ∈ anchor s b)
    {j : m.ι} (hj : j ∈ m.I) (pair : (m.G j).card = 2) :
    Numerical s b x C ε m P₀ := by
  intro E v aux fixed k low high
  apply schedule_interval m h f hb ha hj pair fixed
  · have h₁ := (mul_le_mul_of_nonneg_right e2 (Nat.cast_nonneg x)).trans low
    rw [div_mul_eq_mul_div] at h₁
    have h₂ := (div_le_iff₀ (show (0:ℝ)<t by have := s.tol; positivity)).mp h₁
    rw [mul_comm (k:ℝ)] at h₂
    exact_mod_cast h₂
  · exact Nat.cast_le.mp (high.trans ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left e1 (1-Real.log 2)) (Nat.cast_nonneg _)).trans
      (available_estimate m h hx aux)))

def threshold (s : Scale t) := max (primeThreshold s.r)
  (max (Aux.cutoff s.r s.c t (K₀ s))
    (max (4*K₀ s*(s.d+2)+1) ((16*s.d)^(2*(16*s.d)))))

theorem numerical_interval (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : ℕ) (s : Scale t), ∀ L : ℕ, ∀ᶠ x : ℕ in atTop,
      ∃ (b u : ℕ) (m : Partition s b x) (P₀ : Finset ℕ),
        L ≤ b ∧ threshold s ≤ b ∧ s.At b x ∧ Aux.Fine s.r s.c t (K₀ s) b u ∧
        (∃ j ∈ m.I, (m.G j).card = 2 ∧ m.U j ≤ b^(s.d+1)) ∧
        P₀ ∈ anchor s b ∧ Numerical s b x C ε m P₀ := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max (max (26/ε) (((C:ℝ)+2)/ε)) 2)
  obtain ⟨l,hi⟩ := max_lt_iff.mp ht
  have gt : 2 < t := by exact_mod_cast hi
  have cost (a : ℝ) (ha : a/ε < t) : a/(t:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ he).mp ha).le
  obtain ⟨s⟩ := scales gt.le
  refine ⟨t,s,fun L => ?_⟩
  filter_upwards [s.eventually_base (max L (threshold s)),eventually_ge_atTop (smoothThreshold t)]
    with x root hx
  obtain ⟨b,big,h⟩ := root
  have ⟨lb,th⟩ := max_le_iff.mp big
  have cut := th
  simp only [threshold,max_le_iff] at cut
  obtain ⟨p,f,m₁,m₂⟩ := cut
  obtain ⟨u,hf⟩ := Aux.refine_scale f
  have := s.bounds
  have := s.floor
  obtain ⟨m,j,hj,pair,price⟩ := medium_pair (x:=x) (d:=s.d) (c:=s.c) (K:=K₀ s)
    (by omega) (by omega) s.tol (Nat.mul_le_mul_left _ (by omega)) m₁ m₂
  obtain ⟨P₀,ha⟩ := card_pos.mp ((Nat.pow_pos h.pos).trans (anchor_count h p))
  exact ⟨b,u,m,P₀,lb,th,h,hf,⟨j,hj,pair,price⟩,ha,interpolate_window m
    (cost _ (max_lt_iff.mp l).1) (cost _ (max_lt_iff.mp l).2) h hf hx p ha hj pair⟩

#print axioms numerical_interval
end E1189.Dense
