import CollisionCount

/-! Three equivalent asymptotic collision tests, conditional on deflation.
Only the implication from the sparse test to the superlinear test needs
the deflation hypothesis. -/

namespace Credit357
set_option maxHeartbeats 1200000

/-- Preserve the length while reducing the collision count by a factor b. -/
def Deflation : Prop :=
  ∀ {S : ℕ → ℕ} {m n : ℕ}, Increasing S m n → 0 < n →
    ∀ b : ℕ, 0 < b → ∃ R, Increasing R m (3*b*n) ∧
      b*(collisions R m).card ≤ (collisions S m).card

/-- More than half the number of marks at each fixed positive density. -/
def HalfTarget : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ,
    ∀ {S : ℕ → ℕ} {m n : ℕ}, N ≤ n → n ≤ d*m → Increasing S m n →
      m+1 < 2*(collisions S m).card

/-- The ratio of the collision count to the number of marks tends to
infinity at each fixed positive density. -/
def SuperTarget : Prop :=
  ∀ A d : ℕ, 0 < d → ∃ N : ℕ,
    ∀ {S : ℕ → ℕ} {m n : ℕ}, N ≤ n → n ≤ d*m → Increasing S m n →
      A*(m+1) < (collisions S m).card

/-- Only one reciprocal density d is needed for each requested pair C,D. -/
def SparseTarget : Prop :=
  ∀ C D : ℕ, ∃ d : ℕ, D ≤ d ∧ 0 < d ∧ ∃ N : ℕ,
    ∀ {S : ℕ → ℕ} {m n : ℕ}, N ≤ n → n ≤ d*m → Increasing S m n →
      C*(m+1) < d*(collisions S m).card

theorem sparse_super (reduce : Deflation) (hs : SparseTarget) : SuperTarget := by
  intro A d₀ hd₀
  obtain ⟨d,hd,_,N,test⟩ := hs (6*d₀*A) (3*d₀)
  let b := d/(3*d₀)
  have pos : 0 < 3*d₀ := by omega
  have bp : 0 < b := Nat.succ_le_iff.mp ((Nat.le_div_iff_mul_le pos).mpr
    (show 1*(3*d₀) ≤ d by omega))
  have lo : 3*b*d₀ ≤ d := by
    rw [Nat.mul_comm 3 b,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hi : d ≤ 6*d₀*b := by
    have h : d < (b+1)*(3*d₀) :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have t := Nat.mul_le_mul_right (3*d₀) (show b+1 ≤ b+b by omega)
    rw [Nat.add_mul b b, Nat.mul_comm b (3*d₀), Nat.mul_assoc 3 d₀ b] at t
    rw [Nat.mul_assoc 6 d₀ b]
    omega
  refine ⟨max N 1, ?_⟩
  intro S m n hn dens g
  obtain ⟨R,r,thin⟩ := reduce g (by omega) b bp
  have big : N ≤ 3*b*n := by
    have t := Nat.mul_le_mul_right n (show 1 ≤ 3*b by omega)
    omega
  have newdens : 3*b*n ≤ d*m := by
    have t := Nat.mul_le_mul_left (3*b) dens
    rw [← Nat.mul_assoc] at t
    exact t.trans (Nat.mul_le_mul_right _ lo)
  apply Nat.lt_of_mul_lt_mul_left (a:=6*d₀)
  calc
    _ = 6*d₀*A*(m+1) := by rw [Nat.mul_assoc (6*d₀)]
    _ < d*(collisions R m).card := test big newdens r
    _ ≤ 6*d₀*b*(collisions R m).card := Nat.mul_le_mul_right _ hi
    _ = 6*d₀*(b*(collisions R m).card) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ thin

theorem half_sparse (hh : HalfTarget) : SparseTarget := by
  intro C D
  let d := D+2*(C+1)
  have dp : 0 < d := by unfold d; omega
  obtain ⟨N,test⟩ := hh d dp
  refine ⟨d,by unfold d; omega,dp,N,?_⟩
  intro S m n hn dens g
  have t := Nat.mul_lt_mul_of_pos_left (test hn dens g) (Nat.succ_pos C)
  rw [← Nat.mul_assoc] at t
  calc
    _ ≤ (C+1)*(m+1) := Nat.mul_le_mul_right _ (Nat.le_succ C)
    _ < (C+1)*2*(collisions S m).card := t
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold d; omega)

theorem super_half (hs : SuperTarget) : HalfTarget := by
  intro d hd
  obtain ⟨N,test⟩ := hs 1 d hd
  refine ⟨N,?_⟩
  intro S m n hn dens g
  have h := test hn dens g
  omega

theorem half_iff_sparse (reduce : Deflation) : HalfTarget ↔ SparseTarget :=
  ⟨half_sparse, fun hs => super_half (sparse_super reduce hs)⟩

theorem half_iff_super (reduce : Deflation) : HalfTarget ↔ SuperTarget :=
  ⟨fun hh => sparse_super reduce (half_sparse hh), super_half⟩

theorem sparse_iff_super (reduce : Deflation) : SparseTarget ↔ SuperTarget :=
  ⟨sparse_super reduce, fun hs => half_sparse (super_half hs)⟩

#print axioms sparse_super
#print axioms half_sparse
#print axioms super_half
#print axioms half_iff_sparse
#print axioms half_iff_super
#print axioms sparse_iff_super
end Credit357
