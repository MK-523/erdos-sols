import SharpFillPositions

/-! # Exact size interpolation when each new position replaces one older class -/
namespace E1189.SharpFill
open Finset
open scoped Classical
variable {ι : Type*} {A : Finset ι} {lo hi w copies : ι → ℕ} {k b d : ℕ}

def value (A : Finset ι) (w n : ι → ℕ) : ℕ := ∑ i ∈ A,n i*w i

theorem value_add (A : Finset ι) (w lo c : ι → ℕ) :
    value A w (fun t => lo t + c t) = value A w lo + value A w c := by
  simp only [value,add_mul,sum_add_distrib]

theorem value_split (ok : ∀ i ∈ A,lo i ≤ hi i) (w : ι → ℕ) :
    value A w hi = value A w lo + ∑ i ∈ A,(hi i-lo i)*w i := by
  unfold value
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun i h => by rw [←add_mul,Nat.add_sub_of_le (ok _ h)])

def reserve (A : Finset ι) (w lo hi : ι → ℕ) :=
  ∑ i ∈ A with w i = 1,(hi i - lo i)

theorem interpolate (ok : ∀ i ∈ A,lo i ≤ hi i)
    (cap : ∀ i ∈ A, lo i < hi i → w i ≤ reserve A w lo hi + 1)
    (low : b + value A w lo ≤ k) (high : k ≤ b + value A w hi) :
    ∃ n : ι → ℕ, (∀ i ∈ A, lo i ≤ n i ∧ n i ≤ hi i) ∧ b + value A w n = k := by
  let P := positions A lo hi
  let R := positions (A.filter fun i => w i = 1) lo hi
  let gain := fun p : Position ι => w p.1
  have cnt : R.card = reserve A w lo hi := positions_card _ _ _
  have sub : R ⊆ P := fun p hp => mem_sigma.mpr
    ⟨(mem_filter.mp (mem_sigma.mp hp).1).1,(mem_sigma.mp hp).2⟩
  have unit : ∀ p ∈ R,gain p = 1 := fun _ hp => (mem_filter.mp (mem_sigma.mp hp).1).2
  have bound : ∀ p ∈ P, gain p ≤ R.card + 1 := by
    intro p hp
    obtain ⟨mem,h⟩ := mem_sigma.mp hp
    rw [cnt]
    exact cap _ mem (lt_of_le_of_lt (mem_Ico.mp h).1 (mem_Ico.mp h).2)
  have reach : k - (b + value A w lo) ≤ ∑ p ∈ P,gain p := by
    change k - (b + value A w lo) ≤ ∑ p ∈ positions A lo hi,w p.1
    rw [positions_sum]
    rw [value_split ok] at high
    omega
  obtain ⟨F,hF,hit⟩ := select sub unit bound reach
  obtain ⟨c,hc,eq⟩ := position_counts hF w
  have step : value A w c = k - (b + value A w lo) := eq.trans hit
  refine ⟨fun i => lo i + c i,fun i hi' => ?_,?_⟩
  · dsimp only
    have := hc i
    have := ok i hi'
    omega
  · rw [value_add,step]
    omega

/-- Actual row count. There are b fixed classes and d grid positions
before the n(i) expansions of multiplicity copies(i). -/
def actual (A : Finset ι) (b d : ℕ) (copies n : ι → ℕ) :=
  b + (d - ∑ i ∈ A,n i) + value A copies n

def gain (copies : ι → ℕ) (i : ι) := copies i - 1

theorem actual_eq {n : ι → ℕ} (pos : ∀ i ∈ A,1 ≤ copies i)
    (room : (∑ i ∈ A,n i) ≤ d) (b : ℕ) :
    actual A b d copies n = b+d + value A (gain copies) n := by
  have eq : value A copies n = value A (gain copies) n + (∑ i ∈ A,n i) := by
    unfold value gain
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi'
    exact (show n i*(copies i-1)+n i = n i*copies i by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (pos _ hi')]).symm
  rw [actual,eq]
  omega

theorem exact_size (pos : ∀ i ∈ A,1 ≤ copies i)
    (ok : ∀ i ∈ A,lo i ≤ hi i) (room : (∑ i ∈ A,hi i) ≤ d)
    (cap : ∀ i ∈ A, lo i < hi i → copies i - 1 ≤
      (∑ j ∈ A with copies j = 2,(hi j - lo j)) + 1)
    (low : actual A b d copies lo ≤ k) (high : k ≤ actual A b d copies hi) :
    ∃ n : ι → ℕ, (∀ i ∈ A, lo i ≤ n i ∧ n i ≤ hi i) ∧ actual A b d copies n = k := by
  have units : reserve A (gain copies) lo hi = ∑ j ∈ A with copies j = 2,(hi j-lo j) := by
    unfold reserve gain
    have eq : A.filter (fun i => copies i - 1 = 1) = A.filter (fun i => copies i = 2) := by
      ext i
      simp only [mem_filter]
      exact and_congr_right (fun _ => by omega)
    rw [eq]
  have bd : ∀ i ∈ A,lo i < hi i → gain copies i ≤ reserve A (gain copies) lo hi + 1 := by
    rw [units]
    exact cap
  rw [actual_eq pos ((sum_le_sum ok).trans room)] at low
  rw [actual_eq pos room] at high
  obtain ⟨n,hn,eq⟩ := interpolate ok bd low high
  refine ⟨n,hn,?_⟩
  rw [actual_eq pos ((sum_le_sum (fun i h => (hn i h).2)).trans room),eq]

#print axioms interpolate
#print axioms exact_size
end E1189.SharpFill
