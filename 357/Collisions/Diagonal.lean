import Reduction

/-! One growing sequence of term caps, with a weighted collision test. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2200000

def Grows (f : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, ∃ M : ℕ, ∀ m ≥ M, D ≤ f m

def DiagonalTest (f : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ S : ℕ → ℕ, Increasing S m (f m*m) →
    C*(m+1) < f m*(collisions S m).card

theorem diagonal_super {f : ℕ → ℕ} (fg : Grows f)
    (hs : DiagonalTest f) : SuperTarget := by
  intro A d₀ hd₀
  obtain ⟨N,t⟩ := hs (6*d₀*A)
  obtain ⟨M,low⟩ := fg (3*d₀)
  refine ⟨d₀*(M+N)+1,?_⟩
  intro S m n hn dens g
  have mn : M+N ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left d₀ h.le
    omega
  let d := f m
  have hd : 3*d₀ ≤ d := low m (by omega)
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
  obtain ⟨R,r,thin⟩ := deflation g (by omega) b bp
  have newdens : 3*b*n ≤ d*m := by
    have t := Nat.mul_le_mul_left (3*b) dens
    rw [← Nat.mul_assoc] at t
    exact t.trans (Nat.mul_le_mul_right _ lo)
  have u : Increasing R m (d*m) :=
    ⟨r.zero,r.pos,fun i hi => (r.cap i hi).trans (Nat.add_le_add_left newdens _),r.inc⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=6*d₀)
  calc
    _ = 6*d₀*A*(m+1) := by rw [Nat.mul_assoc (6*d₀)]
    _ < d*(collisions R m).card := t m (by omega) R u
    _ ≤ 6*d₀*b*(collisions R m).card := Nat.mul_le_mul_right _ hi
    _ = 6*d₀*(b*(collisions R m).card) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ thin

theorem diagonal_exists (h : SuperTarget) :
    ∃ f, Grows f ∧ DiagonalTest f := by
  classical
  let P := fun m d : ℕ => ∀ S : ℕ → ℕ, Increasing S m (d*m) →
      d*(m+1) < (collisions S m).card
  let F := fun m => (range (m+1)).filter (P m)
  let f := fun m => if u : (F m).Nonempty then (F m).max' u else 0
  have eventual (d : ℕ) (hd : 0 < d) : ∃ M, ∀ m ≥ M, d ∈ F m := by
    obtain ⟨N,w⟩ := h d d hd
    refine ⟨N+d,?_⟩
    intro m hm
    have := Nat.mul_le_mul_right m (show 1 ≤ d by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun S g => w (by omega) le_rfl g⟩
  have high (d : ℕ) : ∃ M, ∀ m ≥ M, d < f m ∧ P m (f m) := by
    obtain ⟨M,v⟩ := eventual (d+1) (by omega)
    refine ⟨M,?_⟩
    intro m hm
    have u : (F m).Nonempty := ⟨_,v m hm⟩
    unfold f
    rw [dif_pos u]
    exact ⟨le_max' _ _ (v m hm), (mem_filter.mp (max'_mem (F m) u)).2⟩
  refine ⟨f,?_,?_⟩
  · intro D
    obtain ⟨M,v⟩ := high D
    exact ⟨M,fun m hm => (v m hm).1.le⟩
  · intro C
    obtain ⟨M,v⟩ := high C
    refine ⟨M,?_⟩
    intro m hm S g
    obtain ⟨lt,w⟩ := v m hm
    have t := w S g
    have hi := Nat.mul_le_mul_right (collisions S m).card (show 1 ≤ f m by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lt.le) (lt_of_lt_of_le t (by omega))

theorem half_diagonal : HalfTarget ↔ ∃ f, Grows f ∧ DiagonalTest f := by
  refine ⟨fun h => diagonal_exists (half_super.mp h),?_⟩
  rintro ⟨f,g,t⟩
  exact super_half (diagonal_super g t)

#print axioms diagonal_super
#print axioms diagonal_exists
#print axioms half_diagonal
end Credit357
