import Application
/-! A sufficient Fourier fourth-moment estimate for Erdős 357.
The spectral lower bound is an unproved hypothesis. -/
open Finset Count357 Echo357
noncomputable section
namespace Finish357
set_option maxHeartbeats 3200000
variable {N m n L : ℕ} {S : ℕ → ℕ}
local notation "G" => ZMod N

lemma short_inj (g : GoodMarks S m L) (large : 2*L < N) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (e : mark N S i = mark N S j) : i = j := by
  have := g.bound i hi
  have := g.bound j hj
  have eq := recover_nat (a:=S i) (b:=S j) (N:=N) (by omega) (by omega) e
  rcases lt_trichotomy i j with a|a|a
  · have := g.rising _ _ a hj
    omega
  · exact a
  · have := g.rising _ _ a hi
    omega

lemma short_card (g : GoodMarks S m L) (large : 2*L < N)
    {A : Finset ℕ} (hA : ∀ i ∈ A, i ≤ m) : (marks N S A).card = A.card :=
  card_image_iff.mpr (fun i hi j hj => short_inj g large (hA i hi) (hA j hj))

/-- Equality modulo N of two directed differences determines both ordered endpoints. -/
lemma short_difference (g : GoodMarks S m L) (large : 2*L < N)
    {i j k l : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) (hl : l ≤ m)
    (neq : i ≠ j) (e : mark N S j - mark N S i = mark N S l - mark N S k) :
    i = k ∧ j = l := by
  have := g.bound i hi
  have := g.bound j hj
  have := g.bound k hk
  have := g.bound l hl
  have ec : ((S j+S k:ℕ) : G) = ((S l+S i:ℕ) : G) := by
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_eq_sub_iff_add_eq_add.mp e
  have ez := recover_nat (by omega) (by omega) ec
  rcases lt_or_gt_of_ne neq with a|a
  · have := g.rising i j a hj
    have b : k < l := by
      rcases lt_trichotomy k l with h|rfl|h
      · exact h
      · omega
      · have := g.rising l k h hk
        omega
    exact g.unique i j k l a hj b hl (by omega)
  · have := g.rising j i a hi
    have b : l < k := by
      rcases lt_trichotomy l k with h|rfl|h
      · exact h
      · omega
      · have := g.rising k l h hl
        omega
    exact (g.unique j i l k a hi b hk (by omega)).symm

theorem short_thin (g : GoodMarks S m L) (large : 2*L < N)
    {A : Finset ℕ} (hA : ∀ i ∈ A, i ≤ m) : Thin (marks N S A) := by
  intro x hx y hy u hu v hv e ne
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨rfl,rfl⟩ := short_difference g large (hA i hi) (hA j hj)
    (hA k hk) (hA l hl) (fun h => ne (congrArg (mark N S) h.symm)) e
  exact ⟨rfl,rfl⟩



def StrictData (n m : ℕ) (T : ℕ → ℤ) :=
  T 0 = 0 ∧ (∀ i < m, 1 ≤ step T i ∧ step T i ≤ (n:ℤ)) ∧
    (∀ i j, i < j → j < m → step T i < step T j)

def modulus (n m : ℕ) := 2*(m*n)+1
instance (n m : ℕ) : NeZero (modulus n m) := ⟨by unfold modulus;omega⟩

def points (n m : ℕ) (T : ℕ → ℤ) :=
  marks (modulus n m) (fun i => (T i).toNat) (range (m+1))

def minor [NeZero N] (A : Finset G) :=
  ∑ r ∈ (univ : Finset G).erase 0, ‖coeff A r‖ ^ 4

theorem minor_cap [NeZero N] {A : Finset G} (h : Thin A) :
    minor A + (A.card:ℝ)^4 ≤ 2*N*(A.card:ℝ)^2 := by
  have e := mixed h A
  simp only [abs_cross,← sq, ← pow_mul] at e
  have z : ‖coeff A 0‖ = (A.card:ℝ) := by simp [coeff]
  unfold minor
  have fq : (∑ r ∈ (univ : Finset G).erase 0, ‖coeff A r‖ ^ 4) + ‖coeff A 0‖^4 =
       ∑ r : G, ‖coeff A r‖ ^ 4 := sum_erase_add _ _ (mem_univ _)
  rw [z] at fq
  rw [fq]
  norm_num at e
  linarith only [e]

theorem valid_cap {T : ℕ → ℤ} (g : Good n m T) :
    minor (points n m T) + ((m:ℝ)+1)^4 ≤ 2*(modulus n m:ℝ)*((m:ℝ)+1)^2 := by
  have h := to_marks g
  have a : GoodMarks (fun i => (T i).toNat) m (m*n) := by
    refine ⟨?_,h.rising,h.unique⟩
    intro i hi
    apply Int.toNat_le.mpr
    push_cast
    exact (sizes g i hi).2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hi) (Int.natCast_nonneg _))
  have large : 2*(m*n) < modulus n m := Nat.lt_succ_self _
  have rng : ∀ i ∈ range (m+1), i ≤ m := fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)
  have w := minor_cap (short_thin a large rng)
  rw [short_card a large rng,card_range,Nat.cast_add,Nat.cast_one] at w
  exact w

def Target : Prop :=
  ∀ d : ℕ, 0 < d → ∃ cutoff, ∀ n ≥ cutoff, ∀ m T, StrictData n m T → n < d*m →
    (4*(d:ℝ)-1)*(modulus n m:ℝ)*((m:ℝ)+1)^2 ≤ 2*d*minor (points n m T)

theorem sufficient (hyp : Target) : Sublinear := by
  intro d hd
  obtain ⟨u,hu⟩ := hyp d hd
  refine ⟨u,fun n hn m T g => ?_⟩
  by_contra! dense
  have b := hu n hn m T ⟨g.1,g.2.1,g.2.2.1⟩ dense
  have c := valid_cap g
  have z : (modulus n m:ℝ) < 2*d*((m:ℝ)+1)^2 := by
    have dd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h' : (n:ℝ) < d*(m:ℝ) := by exact_mod_cast dense
    unfold modulus
    push_cast
    linarith only [dd,mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg m)]
  have pos : 0 < ((m:ℝ)+1)^2 := by positivity
  linarith only [b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg d),mul_lt_mul_of_pos_right z pos]

theorem finish (hyp : Target) :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (f n:ℝ)) (fun n : ℕ => (n:ℝ))
      ∧ Subexponential := by
  have s := equivalent.mp (sufficient hyp)
  exact ⟨growth_iff.mpr s,s⟩

#print axioms valid_cap
#print axioms finish
end Finish357
