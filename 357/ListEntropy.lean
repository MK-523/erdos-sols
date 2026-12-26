import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entropy formulation of Erdős 357

V n counts increasing valid lists as subsets of {1,...,n}.
The proof uses an independent bit at each prefix mark after scaling by 3.
No bound on V is assumed in the equivalence.
-/
namespace Count357
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

def step (S : ℕ → ℤ) (i : ℕ) := S (i+1) - S i

def Good (n k : ℕ) (S : ℕ → ℤ) : Prop :=
  S 0 = 0 ∧ (∀ i < k, 1 ≤ step S i ∧ step S i ≤ (n : ℤ)) ∧
  (∀ i j, i < j → j < k → step S i < step S j) ∧
  (∀ i j a b, i < j → j ≤ k → a < b → b ≤ k →
    S j-S i = S b-S a → i=a ∧ j=b)

theorem block (S : ℕ → ℤ) (i j : ℕ) (h : i ≤ j) :
    (∑ t ∈ range (j-i), step S (i+t)) = S j-S i := by
  have v := sum_range_sub (fun t => S (i+t)) (j-i)
  simpa [step, ← Nat.add_assoc, Nat.add_sub_of_le h] using v

def values (k : ℕ) (S : ℕ → ℤ) : Finset ℕ :=
  (range k).image (fun i => (step S i).toNat)

noncomputable def lists (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter (fun A => ∃ k S, Good n k S ∧ values k S = A)

noncomputable def V (n : ℕ) := (lists n).card

variable {n k : ℕ} {S : ℕ → ℤ}
theorem represented (g : Good n k S) : values k S ∈ lists n := by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, k, S, g, rfl⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := g.2.1 i (mem_range.mp hi)
  exact mem_Icc.mpr (by omega)

def bit (z : Fin k → Fin 2) (i : ℕ) : ℤ :=
  if h : 0 < i ∧ i ≤ k then ((z ⟨i-1,by omega⟩).val:ℤ) else 0

theorem bit_range (z : Fin k → Fin 2) (i : ℕ) : 0 ≤ bit z i ∧ bit z i ≤ 1 := by
  unfold bit
  split
  · rename_i h
    have := (z ⟨i-1,by omega⟩).isLt
    omega
  · omega

def encode (S : ℕ → ℤ) (z : Fin k → Fin 2) (i : ℕ) : ℤ := 3*S i + bit z i

theorem entry_error (z : Fin k → Fin 2) (i : ℕ) :
    3*step S i-1 ≤ step (encode S z) i ∧ step (encode S z) i ≤ 3*step S i+1 := by
  have := bit_range z i
  have := bit_range z (i+1)
  unfold step encode
  omega

theorem encode_good (g : Good n k S) (z : Fin k → Fin 2) :
    Good (3*n+1) k (encode S z) := by
  refine ⟨by simp [encode,bit,g.1], ?_, ?_, ?_⟩
  · intro i hi
    have := g.2.1 i hi
    have := entry_error (S:=S) z i
    omega
  · intro i j ij jk
    have := g.2.2.1 i j ij jk
    have := entry_error (S:=S) z i
    have := entry_error (S:=S) z j
    omega
  · intro i j a b ij jk ab bk eq
    apply g.2.2.2 i j a b ij jk ab bk
    have := bit_range z i
    have := bit_range z j
    have := bit_range z a
    have := bit_range z b
    unfold encode at eq
    omega

theorem encode_injective (g : Good n k S) :
    Function.Injective (fun z : Fin k → Fin 2 => values k (encode S z)) := by
  intro x y same
  have steps (i : ℕ) (ik : i < k) : step (encode S x) i = step (encode S y) i := by
    have hv : (step (encode S x) i).toNat ∈ values k (encode S y) := by
      rw [← show values k (encode S x) = values k (encode S y) from same]
      exact mem_image.mpr ⟨i,mem_range.mpr ik,rfl⟩
    obtain ⟨j,hj,eq⟩ := mem_image.mp hv
    have jk := mem_range.mp hj
    have := entry_error (S:=S) x i
    have := entry_error (S:=S) y j
    have := (encode_good g x).2.1 i ik
    have := (encode_good g y).2.1 j jk
    rcases lt_trichotomy i j with lt|rfl|gt
    · have := g.2.2.1 i j lt jk
      omega
    · omega
    · have := g.2.2.1 j i gt ik
      omega
  have allbits (i : ℕ) (ik : i ≤ k) : bit x i = bit y i := by
    induction i with
    | zero => simp [bit]
    | succ i ih =>
      have e := steps i ik
      have := ih (by omega)
      unfold step encode at e
      omega
  funext i
  have h := allbits (i.val+1) i.isLt
  apply Fin.ext
  have hlt : i.val+1 ≤ k := i.isLt
  simpa [bit, hlt] using h

theorem binary_lower (g : Good n k S) : 2^k ≤ V (3*n+1) := by
  have h : (univ : Finset (Fin k → Fin 2)).card ≤ (lists (3*n+1)).card :=
    card_le_card_of_injOn (fun z => values k (encode S z))
      (fun z _ => represented (encode_good g z)) (encode_injective g).injOn
  simpa [V,Fintype.card_fun] using h

theorem weighted_upper (K b : ℕ) (hb : b > 0)
    (cap : ∀ k S, Good n k S → k ≤ K) :
    V n * b^n ≤ b^K * (1+b)^n := by
  let U := Icc 1 n
  have size : U.card = n := by simp [U, Nat.card_Icc]
  have prod : (∑ A ∈ U.powerset, b^(U \ A).card) = (1+b)^n := by
    have p := Finset.prod_add (fun _ : ℕ => (1:ℕ)) (fun _ => b) U
    simpa [size] using p.symm
  calc
    V n * b^n = ∑ _A ∈ lists n, b^n := by simp [V]
    _ ≤ ∑ A ∈ lists n, b^K*b^(U \ A).card := by
      apply sum_le_sum
      intro A hA
      obtain ⟨sub,k,S,g,e⟩ := mem_filter.mp hA
      have ha : A.card ≤ K := by
        rw [← e]
        exact le_trans card_image_le (by simpa using cap k S g)
      rw [← pow_add, card_sdiff_of_subset (mem_powerset.mp sub)]
      apply Nat.pow_le_pow_right hb
      change n ≤ K + (U.card - A.card)
      omega
    _ ≤ ∑ A ∈ U.powerset, b^K*b^(U \ A).card := by
      apply sum_le_sum_of_subset
      exact filter_subset _ _
    _ = b^K * (1+b)^n := by rw [← mul_sum, prod]

private theorem small_power (b t : ℕ) (hb : b ≥ 1) :
    b*(1+b)^t + b^t ≤ (b+2^t)*b^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have u := Nat.mul_le_mul_right (1+b) ih
    have pt : 1 ≤ 2^t := Nat.pow_pos (by decide)
    have add : b + 2^t ≤ b*2^t + 1 := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le pt
      rw [hx, hy]
      linarith only [Nat.zero_le (x*y)]
    have v := Nat.mul_le_mul_right (b^t) add
    simp only [pow_succ]
    linarith only [u,v]

theorem finite_rate {d b K : ℕ} (hb : b = 2^(2*d))
    (hk : (2*d)*(2*d)*K ≤ n) (cap : ∀ k S, Good n k S → k ≤ K) :
    V n ^ d ≤ 2^n := by
  have pos : b > 0 := by rw [hb]; exact Nat.pow_pos (by decide)
  have p : (1+b)^(2*d) ≤ 2*b^(2*d) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have t := small_power b (2*d) pos
    rw [← hb] at t
    linarith only [t, Nat.zero_le (b^(2*d))]
  have r : (b^K)^(2*d) ≤ 2^n := by
    rw [hb, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show 2*d*(K*(2*d)) = 2*d*(2*d)*K by ring]
    exact hk
  have m : ((V n)^d)^2 * (b^n)^(2*d) ≤ ((2^n)^2) * (b^n)^(2*d) := by
    calc
      _ = (V n * b^n)^(2*d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      _ ≤ (b^K * (1+b)^n)^(2*d) :=
        Nat.pow_le_pow_left (weighted_upper K b pos cap) _
      _ = (b^K)^(2*d) * ((1+b)^(2*d))^n := by
        rw [mul_pow, ← pow_mul (1+b), ← pow_mul (1+b), Nat.mul_comm n (2*d)]
      _ ≤ 2^n * (2*b^(2*d))^n := Nat.mul_le_mul r (Nat.pow_le_pow_left p n)
      _ = _ := by
        rw [mul_pow, ← pow_mul b, ← pow_mul b, Nat.mul_comm (2*d) n]
        ring
  have fin := Nat.le_of_mul_le_mul_right m (Nat.pow_pos (Nat.pow_pos pos))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ (0:ℕ))).mp fin

/-- The reciprocal-integer formulation of the little-o question. -/
def Sublinear : Prop := ∀ d : ℕ, 0 < d → ∃ N, ∀ n ≥ N, ∀ k S, Good n k S → d*k ≤ n
def Subexponential : Prop := ∀ d : ℕ, 0 < d → ∃ N, ∀ n ≥ N, V n ^ d ≤ 2^n

theorem equivalent : Sublinear ↔ Subexponential := by
  constructor
  · intro sub d hd
    have p : 0 < 2*d*(2*d) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨N,hN⟩ := sub _ p
    refine ⟨N,fun n hn => finite_rate (K:=n/(2*d*(2*d))) rfl
      (Nat.mul_div_le n _) ?_⟩
    intro k S g
    rw [Nat.le_div_iff_mul_le p, Nat.mul_comm]
    exact hN n hn k S g
  · intro sub d hd
    obtain ⟨N,hN⟩ := sub (4*d) (by omega)
    refine ⟨N+1,?_⟩
    intro n hn k S g
    have h := le_trans (Nat.pow_le_pow_left (binary_lower g) (4*d))
      (hN (3*n+1) (by omega))
    rw [← pow_mul, (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)),
        show k*(4*d)=4*(d*k) by ring] at h
    omega


noncomputable def lengths (n : ℕ) := (range (n+1)).filter (fun k => ∃ S, Good n k S)

theorem zero_length (n : ℕ) : (lengths n).Nonempty := by
  refine ⟨0, mem_filter.mpr ⟨by simp, fun _ => 0, rfl, ?_, ?_, ?_⟩⟩
  · intro i hi; omega
  · intro i j lt hj; omega
  · intro i j a b lt hj; omega

noncomputable def f (n : ℕ) := (lengths n).max' (zero_length n)

theorem attained (n : ℕ) : ∃ S, Good n (f n) S :=
  (mem_filter.mp ((lengths n).max'_mem (zero_length n))).2

theorem maximal (g : Good n k S) : k ≤ f n := by
  have rank (i : ℕ) (hi : i < k) : (i:ℤ)+1 ≤ step S i := by
    induction i with
    | zero => simpa using (g.2.1 0 hi).1
    | succ i ih =>
      have := ih (by omega)
      have := g.2.2.1 i (i+1) (by omega) hi
      omega
  have kn : k ≤ n := by
    by_cases h : k = 0
    · omega
    have := rank (k-1) (by omega)
    have := g.2.1 (k-1) (by omega)
    omega
  exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),S,g⟩)

theorem count_from_maximum (n : ℕ) : 2^(f n) ≤ V (3*n+1) := by
  obtain ⟨S,g⟩ := attained n
  exact binary_lower g

/-- Equivalence for the actual maximum, in mathlib's asymptotic notation. -/
theorem growth_iff :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (f n:ℝ)) (fun n : ℕ => (n:ℝ))
    ↔ Subexponential := by
  rw [← equivalent, Asymptotics.isLittleO_iff_nat_mul_le]
  simp only [Filter.eventually_atTop,Real.norm_natCast,← Nat.cast_mul,Nat.cast_le]
  constructor
  · intro small d _
    obtain ⟨N,hN⟩ := small d
    exact ⟨N,fun n hn k S g => le_trans (Nat.mul_le_mul_left d (maximal g)) (hN n hn)⟩
  · intro small d
    by_cases h : d = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨N,hN⟩ := small d (by omega)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨S,g⟩ := attained n
    exact hN n hn _ S g

end Count357
#print axioms Count357.block
#print axioms Count357.encode_good
#print axioms Count357.binary_lower
#print axioms Count357.weighted_upper
#print axioms Count357.finite_rate
#print axioms Count357.equivalent
#print axioms Count357.attained
#print axioms Count357.maximal
#print axioms Count357.count_from_maximum
#print axioms Count357.growth_iff

