import SuffixCredit

namespace Credit357
open Finset
set_option maxHeartbeats 2200000

/-- Literally all ordered pairs of distinct blocks with equal positive sums. -/
def collisions (S : ℕ → ℕ) (m : ℕ) : Finset Pair :=
  let R := range (m+1)
  (R ×ˢ R ×ˢ R ×ˢ R).filter fun ⟨i,j,k,l⟩ =>
    i < j ∧ k < l ∧ (i,j) ≠ (k,l) ∧ S j - S i = S l - S k

def swapBlocks (x : Pair) : Pair :=
  (x.2.2.1,x.2.2.2,x.1,x.2.1)

variable {S : ℕ → ℕ} {m n i j k l : ℕ}

lemma no_tie (g : Increasing S m n) (ij : i < j) (kj : k < j) (jm : j ≤ m)
    (eq : S j - S i = S j - S k) : i = k := by
  have u := strict g ij jm
  have v := strict g kj jm
  rcases lt_trichotomy i k with a|a|a
  · have := strict g a (by omega)
    omega
  · exact a
  · have := strict g a (by omega)
    omega

theorem count_eq (g : Increasing S m n) : (collisions S m).card = ordered S m := by
  have inj : Function.Injective swapBlocks := by
    intro x y e
    have h := congrArg swapBlocks e
    exact h
  have swap (i j k l : ℕ) : (i,j,k,l) ∈ (pairs S m).image swapBlocks ↔
      (k,l,i,j) ∈ pairs S m := by
    change swapBlocks (k,l,i,j) ∈ (pairs S m).image swapBlocks ↔ _
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact (inj e) ▸ hy
    · exact fun h => mem_image_of_mem _ h
  have decomp : collisions S m = pairs S m ∪ (pairs S m).image swapBlocks := by
    ext ⟨i,j,k,l⟩
    rw [mem_union,swap,mem_pairs,mem_pairs]
    simp only [collisions,mem_filter,mem_product,mem_range,Ne,Prod.mk.injEq]
    constructor
    · intro h
      by_cases e : j = l
      · subst l
        have u := no_tie g (i:=i) (k:=k) (j:=j) (by omega) (by omega)
          (by omega) (by omega)
        omega
      · omega
    · intro h
      omega
  have dis : Disjoint (pairs S m) ((pairs S m).image swapBlocks) := by
    apply disjoint_left.mpr
    rintro ⟨i,j,k,l⟩ h u
    rw [mem_pairs] at h
    rw [swap,mem_pairs] at u
    omega
  rw [decomp,card_union_of_disjoint dis,card_image_of_injective _ inj,ordered]
  omega

/-- All sufficiently large inputs at any density strictly above 4/7.
Here k is a positive integer with (7m - 4n)k ≥ n. -/
theorem dense (g : Increasing S m n) {k : ℕ} (hk : 0 < k)
    (large : (32*k)*(16*k) ≤ n) (den : k*(4*n)+n ≤ k*(7*m)) :
    m+1 < 2*(collisions S m).card := by
  let r := n/(16*k) + 1
  have pos : 0 < 16*k := by omega
  have low : 32*k < r := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).mpr large)
  have top : n < r*(16*k) :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have bottom : (r-1)*(16*k) ≤ n := Nat.div_mul_le_self n (16*k)
  have size : 2*n ≤ r*(r+1) := by
    have hi := Nat.mul_le_mul_left r (show 16*k+16*k ≤ r+1 by omega)
    rw [Nat.mul_add] at hi
    omega
  have small : k*(8*r+17) < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 8*r+17 < (r-1)*16 by omega) hk
    rw [Nat.mul_comm k ((r-1)*16), Nat.mul_assoc] at h
    exact lt_of_lt_of_le h bottom
  have hd : 8*r + 8*((n+1)/2) + 13 < 7*m := by
    have cmp : 8*r+17 + 4*n < 7*m := by
      apply Nat.lt_of_mul_lt_mul_left (a:=k)
      rw [Nat.mul_add k (8*r+17)]
      omega
    omega
  rw [count_eq g]
  exact half g size hd

def marks (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => marks a j + a j

theorem from_terms (a : ℕ → ℕ)
    (limits : ∀ i < m, 1 ≤ a i ∧ a i ≤ n)
    (sorted : ∀ i j, i < j → j < m → a i < a j)
    {k : ℕ} (hk : 0 < k) (large : (32*k)*(16*k) ≤ n)
    (den : k*(4*n)+n ≤ k*(7*m)) :
    m+1 < 2*(collisions (marks a) m).card := by
  have g : Increasing (marks a) m n := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i hi
      have := (limits i hi).1
      simp only [marks]
      omega
    · intro i hi
      have := (limits i hi).2
      simp only [marks]
      omega
    · intro i j ij jm
      simp only [marks]
      have := sorted i j ij jm
      omega
  exact dense g hk large den

#print axioms count_eq
#print axioms dense
#print axioms from_terms
end Credit357
