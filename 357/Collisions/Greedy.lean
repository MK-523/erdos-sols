import Perturb

/-! The same labels give all the endpoint estimates simultaneously.
There is no assumption on the original multiplicities. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2500000
variable {S R : ℕ → ℕ} {m n b k : ℕ}

lemma prefix_inc (g : Increasing S m n) (h : k ≤ m) : Increasing S k n :=
  ⟨g.zero,fun i hi => g.pos i (by omega),fun i hi => g.cap i (by omega),
    fun i j ij jk => g.inc i j ij (by omega)⟩

lemma fresh_before (S R : ℕ → ℕ) (m b z : ℕ) (hkm : k < m) :
    fresh (appendLabel S R m b z) k = fresh R k := by
  ext ⟨i,j,p,l⟩
  rw [mem_fresh,mem_fresh]
  by_cases h : i < j ∧ p < l ∧ j < l ∧ l = k+1
  · simp only [appendLabel,if_neg (show i ≠ m+1 by omega),
      if_neg (show j ≠ m+1 by omega),if_neg (show p ≠ m+1 by omega),
      if_neg (show l ≠ m+1 by omega)]
  · omega

theorem greedy_near (g : Increasing S m n) (hn : 0 < n) (hb : 0 < b) :
    ∃ R, Near S R m b ∧ ∀ k < m, (fresh R k).card ≤ (fresh S k).card / b := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,⟨rfl,?_⟩,fun k h => by omega⟩
    intro i hi
    simp [show i = 0 by omega,g.zero,hb]
  | succ m ih =>
    obtain ⟨R,a,good⟩ := ih (prefix_inc g (Nat.le_succ m))
    obtain ⟨z,hz,v⟩ := next_label g hn hb a
    refine ⟨appendLabel S R m b z, extend_near a hz,?_⟩
    intro k hk
    by_cases h : k < m
    · rw [fresh_before S R m b z h]
      exact good k h
    · rwa [show k = m by omega]

lemma no_initial (S : ℕ → ℕ) : pairs S 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j,p,l⟩ h
  rw [mem_pairs] at h
  omega

theorem count_fresh (S : ℕ → ℕ) (m : ℕ) :
    (pairs S m).card = ∑ k ∈ range m, (fresh S k).card := by
  induction m with
  | zero => simp [no_initial]
  | succ m ih =>
    rw [sum_range_succ,← ih,Nat.add_comm (pairs S m).card, fresh_add]

theorem thinning (g : Increasing S m n) (hn : 0 < n) (hb : 0 < b) :
    ∃ R, Increasing R m (3*b*n) ∧ Near S R m b ∧
    (∀ k < m, (fresh R k).card ≤ (fresh S k).card / b) ∧
    (collisions R m).card ≤ 2 * ∑ k ∈ range m, (fresh S k).card / b ∧
    b * (collisions R m).card ≤ (collisions S m).card := by
  obtain ⟨R,a,good⟩ := greedy_near g hn hb
  have gr := near_increasing g hn hb a
  refine ⟨R,gr,a,good,?_⟩
  rw [count_eq gr,count_eq g,ordered,ordered,count_fresh,count_fresh]
  constructor
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun k h => good k (mem_range.mp h))
  · rw [Nat.mul_left_comm, mul_sum]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro k h
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hb).mp (good k (mem_range.mp h))

/-- A uniform endpoint bound can be removed at a fixed cost in the term cap. -/
theorem clean_of_local_bound (g : Increasing S m n) (hn : 0 < n) (hb : 0 < b)
    (small : ∀ k < m, (fresh S k).card < b) :
    ∃ R, Increasing R m (3*b*n) ∧ (collisions R m).card = 0 := by
  obtain ⟨R,gr,_,_,bd,_⟩ := thinning g hn hb
  have z : (∑ k ∈ range m, (fresh S k).card / b) = 0 := by
    apply sum_eq_zero
    exact fun k h => Nat.div_eq_of_lt (small k (mem_range.mp h))
  exact ⟨R,gr,by omega⟩

#print axioms thinning
#print axioms clean_of_local_bound
end Credit357
