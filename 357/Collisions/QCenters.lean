import QDensity
import QSymmetry
import Stride

/-! Fixed-radius local symmetry can hold at scattered indices.
No compatibility between the different neighborhoods is needed. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {S : ℕ → ℕ} {m n H C t K : ℕ} {I : Finset ℕ}

theorem centered_many (g : Increasing S m n) (ht : 2 ≤ H) (level : 8*(C^2*(t+1)) < H)
    (size : radiusBound C H ≤ K) (big : Nat.factorial K ≤ n)
    (hn : H ≤ n) (density : n ≤ C*I.card)
    (room : ∀ i ∈ I, K ≤ i ∧ i+K < m)
    (sym : ∀ i ∈ I, ∀ b ≤ K, termAt S (i-b)+termAt S (i+b) = 2*termAt S i) :
    t*n < (collisions S m).card := by
  let A := I.image (termAt S)
  have im (i : ℕ) (hi : i ∈ I) : i < m := by have := room i hi; omega
  have card : A.card = I.card := by
    unfold A
    apply card_image_of_injOn
    intro i hi j hj eq
    have h := im i hi
    have k := im j hj
    unfold termAt at eq
    rcases lt_trichotomy i j with a|a|a
    · have := g.inc i j a k
      omega
    · exact a
    · have := g.inc j i a h
      omega
  have sub : ∀ x ∈ A, 0 < x ∧ x ≤ n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := g.cap i (im i hi)
    have := g.pos i (im i hi)
    unfold termAt
    omega
  refine many_means ht level size big hn sub (by rwa [card]) ?_
  intro x hx d _ dk odd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,up⟩ := room i hi
  have e : d = 2*(d/2)+1 := by omega
  refine ⟨i-d/2, i+d/2+1, by omega, by omega, by omega, ?_⟩
  have h := symmetric_sum g (i:=i) (k:=d/2) (by omega) (by omega)
    (fun b hb => sym i hi b (by omega))
  rwa [← e] at h

theorem centered_half (g : Increasing S m n)
    (size : radiusBound C (16*C^2+2) ≤ K) (big : Nat.factorial K ≤ n)
    (hn : 16*C^2+2 ≤ n) (density : n ≤ C*I.card)
    (room : ∀ i ∈ I, K ≤ i ∧ i+K < m)
    (sym : ∀ i ∈ I, ∀ b ≤ K, termAt S (i-b)+termAt S (i+b) = 2*termAt S i) :
    m+1 < 2*(collisions S m).card := by
  have many := centered_many (t:=1) (C:=C) (H:=16*C^2+2) g (by omega)
    (by rw [Nat.mul_comm (C^2)]; omega) size big hn density room sym
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have := termLower g (i:=m-1) (by omega)
    have := g.cap (m-1) (by omega)
    omega
  omega

#print axioms centered_many
#print axioms centered_half
end Credit357

/-! Counting changes of consecutive gaps, with no a priori partition. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000

theorem window_cover (B : Finset ℕ) (m K : ℕ) :
    ∃ I : Finset ℕ, m ≤ I.card + 2*K + B.card*(2*K+1) ∧
      (∀ i ∈ I, K ≤ i ∧ i+K < m) ∧
      ∀ i ∈ I, ∀ j, i-K ≤ j → j+2 ≤ i+K → j ∉ B := by
  let J := Ico K (m-K)
  let U := (B ×ˢ range (2*K+1)).image (fun p => p.1-K+p.2)
  let I := J \ U
  have cost : U.card ≤ B.card*(2*K+1) := by
    unfold U
    exact card_image_le.trans (by rw [card_product,card_range])
  have cover : J ⊆ I ∪ U := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi,h⟩))
  refine ⟨I,?_,?_,?_⟩
  · have bound := (card_le_card cover).trans (card_union_le I U)
    unfold J at bound
    rw [Nat.card_Ico] at bound
    omega
  · intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
    omega
  · intro i hi j lo up hj
    apply (mem_sdiff.mp hi).2
    refine mem_image.mpr ⟨(j,i-(j-K)),?_,show j-K+(i-(j-K)) = i by omega⟩
    exact mem_product.mpr ⟨hj,mem_range.mpr (show i-(j-K) < 2*K+1 by omega)⟩

def gapAt (S : ℕ → ℕ) (i : ℕ) := termAt S (i+1) - termAt S i

def changes (S : ℕ → ℕ) (m : ℕ) :=
  (range (m-2)).filter (fun j => gapAt S (j+1) ≠ gapAt S j)

variable {S : ℕ → ℕ} {m n i K C H t h : ℕ}

theorem gap_symmetry (g : Increasing S m n) (left : K ≤ i)
    (right : i+K < m)
    (eqs : ∀ j, i-K ≤ j → j+2 ≤ i+K → gapAt S (j+1) = gapAt S j) :
    ∀ b ≤ K, termAt S (i-b) + termAt S (i+b) = 2*termAt S i := by
  have gaps : ∀ j < 2*K, gapAt S (i-K+j) = gapAt S (i-K) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show i-K+j.succ = i-K+j+1 by omega, eqs (i-K+j) (by omega) (by omega)]
      exact ih (by omega)
  apply progression_symmetry (D:=gapAt S (i-K)) left
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have prior := ih (by omega)
    have inc : termAt S (i-K+j) < termAt S (i-K+j+1) :=
      g.inc (i-K+j) (i-K+j+1) (by omega) (by omega)
    have dg := gaps j (by omega)
    change termAt S (i-K+j+1) - termAt S (i-K+j) = gapAt S (i-K) at dg
    have step : termAt S (i-K+j+1) = termAt S (i-K+j) + gapAt S (i-K) := by omega
    rw [show i-K+j.succ = i-K+j+1 by omega, step, prior,
      Nat.mul_succ (gapAt S (i-K)) j, Nat.add_assoc]

theorem changes_many (g : Increasing S m n) (den : n ≤ C*m)
    (ht : 2 ≤ H) (level : 8*((2*C)^2*(t+1)) < H)
    (size : radiusBound (2*C) H ≤ K) (big : Nat.factorial K ≤ n)
    (hn : H ≤ n) (few : 2*(2*K+(changes S m).card*(2*K+1)) ≤ m) :
    t*n < (collisions S m).card := by
  obtain ⟨I,card,room,avoid⟩ := window_cover (changes S m) m K
  have dens : n ≤ 2*C*I.card := by
    calc
      n ≤ C*m := den
      _ ≤ C*(2*I.card) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  refine centered_many g ht level size big hn dens room ?_
  intro j hj
  obtain ⟨lo,up⟩ := room j hj
  apply gap_symmetry g lo up
  intro k a b
  by_contra ne
  exact avoid j hj k a b (mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩)

theorem changes_half (g : Increasing S m n) (den : n ≤ C*m)
    (size : radiusBound (2*C) (16*(2*C)^2+2) ≤ K)
    (big : Nat.factorial K ≤ n) (hn : 16*(2*C)^2+2 ≤ n)
    (few : 2*(2*K+(changes S m).card*(2*K+1)) ≤ m) :
    m+1 < 2*(collisions S m).card := by
  have many := changes_many (H:=16*(2*C)^2+2) (t:=1) g den (by omega)
    (by rw [Nat.mul_comm ((2*C)^2)]; omega) size big hn few
  have mn : m ≤ n := by
    by_cases mm : m = 0
    · omega
    have := termLower g (i:=m-1) (by omega)
    have := g.cap (m-1) (by omega)
    omega
  omega

theorem grouped_changes_many (g : Increasing S m n) (hp : 0 < h)
    (den : h*n ≤ C*(m/h)) (ht : 2 ≤ H) (level : 8*((2*C)^2*(t+1)) < H)
    (size : radiusBound (2*C) H ≤ K) (big : Nat.factorial K ≤ h*n) (hn : H ≤ h*n)
    (few : 2*(2*K+(changes (stride S h) (m/h)).card*(2*K+1)) ≤ m/h) :
    t*(h*n) < (collisions S m).card :=
  (changes_many (stride_increasing g hp) den ht level size big hn few).trans_le
    (stride_bound g hp)

#print axioms window_cover
#print axioms gap_symmetry
#print axioms changes_many
#print axioms changes_half
#print axioms grouped_changes_many

/-- At any fixed density and any fixed linear collision cap, at least
a fixed positive fraction of the gaps must change. -/
theorem linear_changes (C t : ℕ) :
    ∃ D N : ℕ, 0 < D ∧ ∀ (S : ℕ → ℕ) (m n : ℕ), N ≤ n → Increasing S m n →
      n ≤ C*m → (collisions S m).card ≤ t*n → m < D*(changes S m).card := by
  let H := 8*((2*C)^2*(t+1))+2
  let K := radiusBound (2*C) H
  refine ⟨4*(2*K+1),Nat.factorial K+H+C*(8*K)+1,by omega,?_⟩
  intro S m n large g den low
  have wide : 8*K < m := by
    by_contra! neg
    have := Nat.mul_le_mul_left C neg
    omega
  by_contra! few
  have counted : 2*(2*K+(changes S m).card*(2*K+1)) ≤ m := by
    rw [Nat.mul_assoc 4, Nat.mul_comm (2*K+1)] at few
    omega
  have more := changes_many (H:=H) (K:=K) (t:=t) g den
    (by unfold H; omega) (by unfold H; omega) le_rfl (by omega) (by omega) counted
  exact Nat.not_lt_of_ge low more

#print axioms linear_changes

end Credit357
